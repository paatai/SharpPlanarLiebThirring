import LTSmallExp.Comparison.Reduction.BandFormsDefs

/-!
# Section 9: the general steps of (realform)

(paper, lines 1531–1535.) Proofs of the two general steps of `Reduction/BandForms.lean` for a
band with pieces `P` (the wells or cores, the tails of the fast sites, the very fast inner
pieces, `D_m` and `R`) satisfying `PiecesOK`:

* `BandSites.negCount_le_formIndex_bandSrcForm` (Birman–Schwinger with split sources):
  `N_V(e^x) ≤ n_+(bandSrcForm x)`. A test function `φ` of negative energy gives the source tuple
  `f = (√P φ)_P` with `‖f‖² = ⟪Sf, φ⟫ = ∫(Σ_P P)φ² ≥ ∫Vφ² > ‖φ‖_k²`, and with `w = G_k Sf` the
  inequality `0 ≤ ‖w − φ‖_k²` gives `⟪Sf, G_k Sf⟫ ≥ 2‖f‖² − ‖φ‖_k² > ‖f‖²`. The map `φ ↦ f` is
  injective on a test space of negative energy, so its image is a positive subspace of the same
  dimension.
* `BandSites.formIndex_bandSrcForm_le_fast` (one restriction per fast site):
  `n_+(bandSrcForm x) ≤ #fast + n_+(fastRedForm x)`. Write the core input of the fast site `j` as
  `c_j √C_j + h_j`, `h_j ⊥ √C_j`, so `f = f' + Σ_j c_j √C_j` with `f' = fastProj f`. With
  `β_j = m_j c_j` (`m_j = ∫C_j`), `a = fastA x f'` and `M = (⟪μ_j⁰, G_k μ_l⁰⟫)`,
  `Sf = Sf' + Σ_j β_j μ_j⁰` and `‖f‖² = ‖f'‖² + Σ_j m_j c_j²`, so
  `⟪Sf, G_k Sf⟫ − ‖f‖² = ⟪Sf', G_k Sf'⟫ + 2β·a + β·Mβ − ‖f'‖² − Σ_j m_j c_j²`. On the subspace
  `β = −Γ⁻¹a`, `Γ = g⁻¹ + M`, of codimension at most `#fast` this is
  `⟪Sf', G_k Sf'⟫ − a·Γ⁻¹a − ‖f'‖² − g⁻¹|β|² − Σ_j m_j c_j²` (`schur_value`), at most the reduced
  form.
-/

open MeasureTheory Matrix Set Metric Filter Topology
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L2 L2C H1 toL2 toL2Fun negCount formIndex)

/-! ### Multiplication operators and the resolvent -/

theorem bddMulL2_eq_mulL2 {T : Plane → ℝ} {b : ℝ} (hTm : Measurable T) (hTb : ∀ y, |T y| ≤ b) :
    bddMulL2 T = LTFixedRank.mulL2 T hTm hTb := by
  rw [bddMulL2, dite_eq_left ⟨hTm, b, hTb⟩]
  rfl

/-- Multiplication by a real function is symmetric. -/
theorem inner_bddMulL2_comm (T : Plane → ℝ) (f g : L2) :
    ⟪bddMulL2 T f, g⟫_ℝ = ⟪f, bddMulL2 T g⟫_ℝ := by
  by_cases h : Measurable T ∧ ∃ b : ℝ, ∀ y, |T y| ≤ b
  · obtain ⟨hTm, b, hTb⟩ := h
    rw [bddMulL2_eq_mulL2 hTm hTb, LTFixedRank.inner_mulL2, real_inner_comm,
      LTFixedRank.inner_mulL2]
    exact integral_congr_ae (Eventually.of_forall fun y => by ring)
  · simp [bddMulL2, dite_eq_right h]

theorem inner_mulSqrt_comm (W : Plane → ℝ) (f g : L2) :
    ⟪mulSqrt W f, g⟫_ℝ = ⟪f, mulSqrt W g⟫_ℝ :=
  inner_bddMulL2_comm _ f g

theorem coeFn_mulSqrt {W : Plane → ℝ} {B : ℝ} (hWm : Measurable W) (hWB : ∀ y, W y ≤ B)
    (f : L2) : (mulSqrt W f : Plane → ℝ) =ᵐ[volume] fun y => Real.sqrt (W y) * f y :=
  ElimEmb.coeFn_bddMulL2 hWm.sqrt (b := Real.sqrt B) (fun y => by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt (hWB y)) f

/-- The real resolvent is symmetric. -/
theorem inner_resolventL_comm (x : ℝ) (f g : L2) :
    ⟪resolventL x f, g⟫_ℝ = ⟪f, resolventL x g⟫_ℝ := by
  obtain ⟨wf, hwf, hf⟩ := ElimMul.resolvent_zero_spec (Real.exp_pos x) f
  obtain ⟨wg, hwg, hg⟩ := ElimMul.resolvent_zero_spec (Real.exp_pos x) g
  simp only [resolventL, ContinuousLinearMap.coe_coe]
  rw [← hwf, ← hwg, real_inner_comm, ← hg wf, LTFixedRank.innerU_comm, hf wg]

/-! ### The Schur complement -/

/-- For `Γ = t + M`, `M` symmetric, and `β = −Γ⁻¹a`:
`2⟨β, a⟩ + ⟨β, Mβ⟩ + ⟨a, Γ⁻¹a⟩ = −t|β|²`. No invertibility is needed. -/
theorem schur_value {n : Type*} [Fintype n] [DecidableEq n] {t : ℝ} {M : Matrix n n ℝ}
    (hM : Mᵀ = M) {a β : n → ℝ} (hβ : β = -((t • (1 : Matrix n n ℝ) + M)⁻¹ *ᵥ a)) :
    2 * (β ⬝ᵥ a) + β ⬝ᵥ (M *ᵥ β) + a ⬝ᵥ ((t • (1 : Matrix n n ℝ) + M)⁻¹ *ᵥ a) =
      -(t * (β ⬝ᵥ β)) := by
  set Γ := t • (1 : Matrix n n ℝ) + M with hΓ
  have hΓT : Γᵀ = Γ := by rw [hΓ, transpose_add, transpose_smul, transpose_one, hM]
  have hGG : Γ⁻¹ * Γ * Γ⁻¹ = Γ⁻¹ := by
    by_cases h : IsUnit Γ.det
    · rw [nonsing_inv_mul _ h, one_mul]
    · rw [nonsing_inv_apply_not_isUnit _ h, zero_mul, zero_mul]
  have hu : Γ⁻¹ *ᵥ a = a ᵥ* Γ⁻¹ := by
    rw [← mulVec_transpose, transpose_nonsing_inv, hΓT]
  have hq : (Γ⁻¹ *ᵥ a) ⬝ᵥ (Γ *ᵥ (Γ⁻¹ *ᵥ a)) = a ⬝ᵥ (Γ⁻¹ *ᵥ a) := by
    nth_rw 1 [hu]
    rw [← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hGG]
  have hM' : M = Γ - t • 1 := by rw [hΓ]; abel
  subst hβ
  rw [hM']
  simp only [sub_mulVec, smul_mulVec, one_mulVec, mulVec_neg, neg_dotProduct,
    dotProduct_neg, dotProduct_sub, dotProduct_smul, smul_eq_mul, neg_neg]
  rw [hq, dotProduct_comm (Γ⁻¹ *ᵥ a) a]
  ring

/-! ### Coordinates of source tuples -/

namespace BandSrc

variable {ι : Type*}

theorem pen_apply [Fintype ι] (f g : BandSrc ι) :
    pen f g = ∑ i, ⟪pW f i, pW g i⟫_ℝ + ∑ i, ⟪pT f i, pT g i⟫_ℝ + ∑ i, ⟪pI f i, pI g i⟫_ℝ +
      ⟪pM f, pM g⟫_ℝ + ⟪pR f, pR g⟫_ℝ := by
  simp [pen, LinearMap.sum_apply, LinearMap.compl₁₂_apply]

theorem pen_comm [Fintype ι] (f g : BandSrc ι) : pen f g = pen g f := by
  simp only [pen_apply, real_inner_comm]

variable [DecidableEq ι] (j : ι) (v : L2)

theorem pW_inW : pW (inW j v) = Pi.single j v := rfl

theorem pT_inW : pT (inW j v) = 0 := rfl

theorem pI_inW : pI (inW j v) = 0 := rfl

theorem pM_inW : pM (inW j v) = 0 := rfl

theorem pR_inW : pR (inW j v) = 0 := rfl

theorem pen_inW [Fintype ι] (g : BandSrc ι) : pen (inW j v) g = ⟪v, pW g j⟫_ℝ := by
  rw [pen_apply, pW_inW, pT_inW, pI_inW, pM_inW, pR_inW,
    Fintype.sum_eq_single j fun i hi => by rw [Pi.single_eq_of_ne hi, inner_zero_left]]
  simp

end BandSrc

namespace BandSites

variable {ι : Type*} [Fintype ι] (S : BandSites ι)

open BandSrc

theorem srcMap_apply (f : BandSrc ι) :
    S.srcMap f = ∑ i, mulSqrt (S.wellPiece i) (pW f i) + ∑ i, mulSqrt (S.tailPiece i) (pT f i) +
      ∑ j, mulSqrt (S.vfPiece j) (pI f j) + mulSqrt S.midPiece (pM f) +
        mulSqrt S.resPiece (pR f) := by
  simp [srcMap, LinearMap.sum_apply]

theorem bandSrcForm_apply (x : ℝ) (f g : BandSrc ι) :
    S.bandSrcForm x f g =
      2 * Real.pi * (⟪S.srcMap f, resolventL x (S.srcMap g)⟫_ℝ - pen f g) := by
  simp [bandSrcForm, LinearMap.compl₁₂_apply]

theorem srcMap_inW [DecidableEq ι] (j : ι) (v : L2) :
    S.srcMap (inW j v) = mulSqrt (S.wellPiece j) v := by
  rw [srcMap_apply, pW_inW, pT_inW, pI_inW, pM_inW, pR_inW,
    Fintype.sum_eq_single j fun i hi => by rw [Pi.single_eq_of_ne hi, map_zero]]
  simp

/-! ### Bounds on the pieces -/

variable {S}

theorem wellPiece_le (hS : S.PiecesOK) (i : ι) (y : Plane) : S.wellPiece i y ≤ S.pieceSum y := by
  have h1 := Finset.single_le_sum (fun i _ => hS.nonneg_well i y) (Finset.mem_univ i)
  have h2 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hS.nonneg_tail i y
  have h3 := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hS.nonneg_vf j y
  have := hS.nonneg_mid y
  have := hS.nonneg_res y
  rw [pieceSum]; linarith


theorem tailPiece_le (hS : S.PiecesOK) (i : ι) (y : Plane) : S.tailPiece i y ≤ S.pieceSum y := by
  have h1 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hS.nonneg_well i y
  have h2 := Finset.single_le_sum (fun i _ => hS.nonneg_tail i y) (Finset.mem_univ i)
  have h3 := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hS.nonneg_vf j y
  have := hS.nonneg_mid y
  have := hS.nonneg_res y
  rw [pieceSum]; linarith

theorem vfPiece_le (hS : S.PiecesOK) (j : ι) (y : Plane) : S.vfPiece j y ≤ S.pieceSum y := by
  have h1 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hS.nonneg_well i y
  have h2 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hS.nonneg_tail i y
  have h3 := Finset.single_le_sum (fun j _ => hS.nonneg_vf j y) (Finset.mem_univ j)
  have := hS.nonneg_mid y
  have := hS.nonneg_res y
  rw [pieceSum]; linarith

theorem midPiece_le (hS : S.PiecesOK) (y : Plane) : S.midPiece y ≤ S.pieceSum y := by
  have h1 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hS.nonneg_well i y
  have h2 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hS.nonneg_tail i y
  have h3 := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hS.nonneg_vf j y
  have := hS.nonneg_res y
  rw [pieceSum]; linarith

theorem resPiece_le (hS : S.PiecesOK) (y : Plane) : S.resPiece y ≤ S.pieceSum y := by
  have h1 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hS.nonneg_well i y
  have h2 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hS.nonneg_tail i y
  have h3 := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hS.nonneg_vf j y
  have := hS.nonneg_mid y
  rw [pieceSum]; linarith

theorem pieceSum_nonneg (hS : S.PiecesOK) (y : Plane) : 0 ≤ S.pieceSum y :=
  (hS.nonneg_res y).trans (resPiece_le hS y)

/-! ### Birman–Schwinger with split sources -/

variable (S) in
/-- The source tuple `(√P v)_P` of `v ∈ L²`. -/
def srcIn : L2 →ₗ[ℝ] BandSrc ι :=
  (LinearMap.pi fun i => mulSqrt (S.wellPiece i)).prod
    ((LinearMap.pi fun i => mulSqrt (S.tailPiece i)).prod
      ((LinearMap.pi fun j => mulSqrt (S.vfPiece j)).prod
        ((mulSqrt S.midPiece).prod (mulSqrt S.resPiece))))

variable (S) in
theorem pW_srcIn (v : L2) : pW (S.srcIn v) = fun i => mulSqrt (S.wellPiece i) v := rfl

variable (S) in
theorem pT_srcIn (v : L2) : pT (S.srcIn v) = fun i => mulSqrt (S.tailPiece i) v := rfl

variable (S) in
theorem pI_srcIn (v : L2) : pI (S.srcIn v) = fun j => mulSqrt (S.vfPiece j) v := rfl

variable (S) in
theorem pM_srcIn (v : L2) : pM (S.srcIn v) = mulSqrt S.midPiece v := rfl

variable (S) in
theorem pR_srcIn (v : L2) : pR (S.srcIn v) = mulSqrt S.resPiece v := rfl

variable (S) in
/-- `⟪S(√P v)_P, v⟫ = Σ_P ‖√P v‖²`. -/
theorem inner_srcMap_srcIn (v : L2) :
    ⟪S.srcMap (S.srcIn v), v⟫_ℝ = pen (S.srcIn v) (S.srcIn v) := by
  rw [srcMap_apply, pen_apply]
  simp only [inner_add_left, sum_inner, inner_mulSqrt_comm _ _ v]
  rfl

theorem inner_mulSqrt_ofTest {P : Plane → ℝ} {B : ℝ} (hPm : Measurable P) (hP0 : ∀ y, 0 ≤ P y)
    (hPB : ∀ y, P y ≤ B) (φ : LTFixedRank.testFunctions) :
    ⟪mulSqrt P (toL2 (LTFixedRank.ofTest φ)), mulSqrt P (toL2 (LTFixedRank.ofTest φ))⟫_ℝ =
      ∫ y, P y * (φ : Plane → ℝ) y ^ 2 := by
  have hv : (toL2 (LTFixedRank.ofTest φ) : Plane → ℝ) =ᵐ[volume] φ := by
    rw [LTFixedRank.toL2_ofTest]; exact MemLp.coeFn_toLp _
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulSqrt hPm hPB (toL2 (LTFixedRank.ofTest φ)), hv] with y h1 h2
  rw [h1, h2, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, mul_pow,
    Real.sq_sqrt (hP0 y)]

/-- `Σ_P ‖√P φ‖² = ∫ (Σ_P P) φ²` for a test function `φ`. -/
theorem pen_srcIn_ofTest (hS : S.PiecesOK) (φ : LTFixedRank.testFunctions) :
    pen (S.srcIn (toL2 (LTFixedRank.ofTest φ))) (S.srcIn (toL2 (LTFixedRank.ofTest φ))) =
      ∫ y, S.pieceSum y * (φ : Plane → ℝ) y ^ 2 := by
  obtain ⟨B, hB⟩ := hS.bdd
  have hφ := LTFixedRank.memLp_of_mem φ.2 2
  have hW := fun i => integrable_mul_sq_of_bounded (hS.meas_well i) (hS.nonneg_well i)
    (fun y => (wellPiece_le hS i y).trans (hB y)) hφ
  have hT := fun i => integrable_mul_sq_of_bounded (hS.meas_tail i) (hS.nonneg_tail i)
    (fun y => (tailPiece_le hS i y).trans (hB y)) hφ
  have hD := fun j => integrable_mul_sq_of_bounded (hS.meas_vf j) (hS.nonneg_vf j)
    (fun y => (vfPiece_le hS j y).trans (hB y)) hφ
  have hM := integrable_mul_sq_of_bounded hS.meas_mid hS.nonneg_mid
    (fun y => (midPiece_le hS y).trans (hB y)) hφ
  have hR := integrable_mul_sq_of_bounded hS.meas_res hS.nonneg_res
    (fun y => (resPiece_le hS y).trans (hB y)) hφ
  have hsplit : (fun y => S.pieceSum y * (φ : Plane → ℝ) y ^ 2) =
      fun y => ∑ i, S.wellPiece i y * (φ : Plane → ℝ) y ^ 2 +
        ∑ i, S.tailPiece i y * (φ : Plane → ℝ) y ^ 2 +
        ∑ j, S.vfPiece j y * (φ : Plane → ℝ) y ^ 2 + S.midPiece y * (φ : Plane → ℝ) y ^ 2 +
        S.resPiece y * (φ : Plane → ℝ) y ^ 2 := by
    funext y; simp only [pieceSum, add_mul, Finset.sum_mul]
  have iW := integrable_finsetSum Finset.univ fun i _ => hW i
  have iT := integrable_finsetSum Finset.univ fun i _ => hT i
  have iD := integrable_finsetSum Finset.univ fun j _ => hD j
  have i1 : Integrable fun y => ∑ i, S.wellPiece i y * (φ : Plane → ℝ) y ^ 2 +
      ∑ i, S.tailPiece i y * (φ : Plane → ℝ) y ^ 2 := iW.add iT
  have i2 : Integrable fun y => ∑ i, S.wellPiece i y * (φ : Plane → ℝ) y ^ 2 +
      ∑ i, S.tailPiece i y * (φ : Plane → ℝ) y ^ 2 +
        ∑ j, S.vfPiece j y * (φ : Plane → ℝ) y ^ 2 := i1.add iD
  have i3 : Integrable fun y => ∑ i, S.wellPiece i y * (φ : Plane → ℝ) y ^ 2 +
      ∑ i, S.tailPiece i y * (φ : Plane → ℝ) y ^ 2 +
        ∑ j, S.vfPiece j y * (φ : Plane → ℝ) y ^ 2 + S.midPiece y * (φ : Plane → ℝ) y ^ 2 :=
    i2.add hM
  rw [hsplit, integral_add i3 hR, integral_add i2 hM, integral_add i1 iD, integral_add iW iT,
    integral_finsetSum _ fun i _ => hW i, integral_finsetSum _ fun i _ => hT i,
    integral_finsetSum _ fun j _ => hD j, pen_apply]
  simp only [pW_srcIn, pT_srcIn, pI_srcIn, pM_srcIn, pR_srcIn]
  rw [Finset.sum_congr rfl fun i _ => inner_mulSqrt_ofTest (hS.meas_well i) (hS.nonneg_well i)
      (fun y => (wellPiece_le hS i y).trans (hB y)) φ,
    Finset.sum_congr rfl fun i _ => inner_mulSqrt_ofTest (hS.meas_tail i) (hS.nonneg_tail i)
      (fun y => (tailPiece_le hS i y).trans (hB y)) φ,
    Finset.sum_congr rfl fun j _ => inner_mulSqrt_ofTest (hS.meas_vf j) (hS.nonneg_vf j)
      (fun y => (vfPiece_le hS j y).trans (hB y)) φ,
    inner_mulSqrt_ofTest hS.meas_mid hS.nonneg_mid (fun y => (midPiece_le hS y).trans (hB y)) φ,
    inner_mulSqrt_ofTest hS.meas_res hS.nonneg_res (fun y => (resPiece_le hS y).trans (hB y)) φ]

/-- A test function of negative energy gives a source tuple on which the band form is
positive: with `w = G_k Sf`, `0 ≤ ‖w − φ‖_k²` gives `⟪Sf, G_k Sf⟫ ≥ 2⟪Sf, φ⟫ − ‖φ‖_k²`,
and `‖φ‖_k² < ∫Vφ² ≤ ⟪Sf, φ⟫ = ‖f‖²`. -/
theorem bandSrcForm_srcIn_pos (hS : S.PiecesOK) (x : ℝ) (φ : LTFixedRank.testFunctions)
    (hφ : LTFixedRank.energy (S.bs S.V) φ + Real.exp x ^ 2 * LTFixedRank.massSq φ < 0) :
    0 < S.bandSrcForm x (S.srcIn (toL2 (LTFixedRank.ofTest φ)))
      (S.srcIn (toL2 (LTFixedRank.ofTest φ))) := by
  obtain ⟨B, hB⟩ := hS.bdd
  have hφ2 := LTFixedRank.memLp_of_mem φ.2 2
  have hUm : Measurable S.pieceSum :=
    ((((Finset.measurable_sum _ fun i _ => hS.meas_well i).add
      (Finset.measurable_sum _ fun i _ => hS.meas_tail i)).add
        (Finset.measurable_sum _ fun j _ => hS.meas_vf j)).add hS.meas_mid).add hS.meas_res
  have hU := integrable_mul_sq_of_bounded hUm (pieceSum_nonneg hS) hB hφ2
  have hA := inner_srcMap_srcIn S (toL2 (LTFixedRank.ofTest φ))
  have hpen := pen_srcIn_ofTest hS φ
  have hV : ∫ y, S.bs S.V y * (φ : Plane → ℝ) y ^ 2 ≤
      ∫ y, S.pieceSum y * (φ : Plane → ℝ) y ^ 2 := by
    by_cases hi : Integrable fun y => S.bs S.V y * (φ : Plane → ℝ) y ^ 2
    · exact integral_mono hi hU fun y => mul_le_mul_of_nonneg_right (hS.le y) (sq_nonneg _)
    · rw [integral_undef hi]
      exact integral_nonneg fun y => mul_nonneg (pieceSum_nonneg hS y) (sq_nonneg _)
  obtain ⟨w, hw, hweak⟩ := ElimMul.resolvent_zero_spec (Real.exp_pos x)
    (S.srcMap (S.srcIn (toL2 (LTFixedRank.ofTest φ))))
  have hX : ⟪S.srcMap (S.srcIn (toL2 (LTFixedRank.ofTest φ))),
      resolventL x (S.srcMap (S.srcIn (toL2 (LTFixedRank.ofTest φ))))⟫_ℝ =
        LTFixedRank.innerU (Real.exp x) w w := by
    rw [resolventL, ContinuousLinearMap.coe_coe, ← hw, hweak w]
  have hwh := hweak (LTFixedRank.ofTest φ)
  have hN : LTFixedRank.innerU (Real.exp x) (LTFixedRank.ofTest φ) (LTFixedRank.ofTest φ) =
      LTFixedRank.gradSq φ + Real.exp x ^ 2 * LTFixedRank.massSq φ := by
    rw [LTFixedRank.innerU_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      LTFixedRank.norm_grad_ofTest_sq, LTFixedRank.norm_toL2_ofTest_sq]
  have hsq : 0 ≤ LTFixedRank.innerU (Real.exp x) (w - LTFixedRank.ofTest φ)
      (w - LTFixedRank.ofTest φ) := by
    rw [LTFixedRank.innerU_apply]
    exact add_nonneg real_inner_self_nonneg (mul_nonneg (sq_nonneg _) real_inner_self_nonneg)
  have hexp : LTFixedRank.innerU (Real.exp x) (w - LTFixedRank.ofTest φ)
      (w - LTFixedRank.ofTest φ) = LTFixedRank.innerU (Real.exp x) w w -
        2 * LTFixedRank.innerU (Real.exp x) w (LTFixedRank.ofTest φ) +
          LTFixedRank.innerU (Real.exp x) (LTFixedRank.ofTest φ) (LTFixedRank.ofTest φ) := by
    simp only [map_sub, _root_.sub_apply]
    rw [LTFixedRank.innerU_comm _ (LTFixedRank.ofTest φ) w]
    ring
  have hen : LTFixedRank.gradSq φ + Real.exp x ^ 2 * LTFixedRank.massSq φ <
      ∫ y, S.bs S.V y * (φ : Plane → ℝ) y ^ 2 := by
    rw [LTFixedRank.energy] at hφ; rw [LTFixedRank.gradSq]; linarith
  rw [bandSrcForm_apply]
  refine mul_pos (by positivity) ?_
  linarith

/-- **Birman–Schwinger with split sources** (line 1531). -/
theorem negCount_le_formIndex_bandSrcForm (hS : S.PiecesOK) (x : ℝ) :
    negCount (S.bs S.V) (Real.exp x) ≤ formIndex (Ioi 0) (S.bandSrcForm x) := by
  unfold LTFixedRank.negCount
  refine iSup_le fun F => iSup_le fun hF => iSup_le fun hFfin => iSup_le fun hneg => ?_
  let Ψ : F →ₗ[ℝ] BandSrc ι := S.srcIn ∘ₗ toL2.toLinearMap ∘ₗ LTFixedRank.ofTest ∘ₗ
    Submodule.inclusion hF
  have hpos : ∀ φ : F, φ ≠ 0 → 0 < S.bandSrcForm x (Ψ φ) (Ψ φ) := fun φ hφ =>
    bandSrcForm_srcIn_pos hS x (Submodule.inclusion hF φ)
      (hneg φ φ.2 fun h => hφ (Submodule.coe_eq_zero.1 h))
  have hinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro φ hφ
    by_contra h
    have := hpos φ h
    rw [LinearMap.mem_ker.1 hφ] at this
    simp at this
  rw [← LinearMap.finrank_range_of_inj hinj]
  refine LTFixedRank.le_formIndex (LinearMap.range Ψ) fun y hy hy0 => ?_
  obtain ⟨φ, rfl⟩ := LinearMap.mem_range.1 hy
  exact hpos φ fun h => hy0 (by rw [h, map_zero])

/-! ### One restriction per fast site -/

omit [Fintype ι] in
variable (S) in
theorem coreCoef_apply (j : ι) (g : BandSrc ι) :
    S.coreCoef j g = (mass (S.bs (S.C j)))⁻¹ * ⟪S.coreDir j, pW g j⟫_ℝ := by
  simp [coreCoef]

omit [Fintype ι] in
variable (S) in
open Classical in
theorem fastProj_apply (f : BandSrc ι) :
    S.fastProj f = f - ∑ j : S.fast, S.coreCoef j f • inW (j : ι) (S.coreDir j) := by
  rw [fastProj, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.sum_apply,
    ← Finset.sum_coe_sort]
  simp [LinearMap.smulRight_apply]

variable (S) in
open Classical in
theorem fastRedForm_apply (x : ℝ) (f : BandSrc ι) :
    S.fastRedForm x f f = 2 * Real.pi *
      (⟪S.srcMap (S.fastProj f), resolventL x (S.srcMap (S.fastProj f))⟫_ℝ -
        S.fastA x (S.fastProj f) ⬝ᵥ ((S.fastGram x)⁻¹ *ᵥ S.fastA x (S.fastProj f)) -
          pen (S.fastProj f) (S.fastProj f)) := by
  simp [fastRedForm, LinearMap.compl₁₂_apply, Matrix.toBilin'_apply']

/-- The core of a fast site: `‖√C_j‖² = m_j` and `√C_j · √C_j = m_j μ_j⁰`. -/
theorem fast_core (hS : S.PiecesOK) {j : ι} (hj : j ∈ S.fast) (hm : 0 < mass (S.bs (S.C j))) :
    ‖S.coreDir j‖ ^ 2 = mass (S.bs (S.C j)) ∧
      mulSqrt (S.wellPiece j) (S.coreDir j) = mass (S.bs (S.C j)) • S.coreDens j := by
  classical
  have hw : S.wellPiece j = S.bs (S.C j) := by simp [wellPiece, hj]
  obtain ⟨B, hB⟩ := hS.bdd
  have hCm : Measurable (S.bs (S.C j)) := hw ▸ hS.meas_well j
  have hC0 : ∀ y, 0 ≤ S.bs (S.C j) y := hw ▸ hS.nonneg_well j
  have hCB : ∀ y, S.bs (S.C j) y ≤ B := fun y => hw ▸ (wellPiece_le hS j y).trans (hB y)
  have hCi : Integrable (S.bs (S.C j)) := Integrable.of_integral_ne_zero hm.ne'
  have hsq : MemLp (fun y => Real.sqrt (S.bs (S.C j) y)) 2 volume :=
    memLp_sqrt_of_integrable hCm.aestronglyMeasurable hC0 hCi
  have hdir : S.coreDir j = sqrtL2 (S.bs (S.C j)) := by
    rw [coreDir, LTFixedRank.toL2Fun, dite_eq_left hsq, sqrtL2_of_memLp hsq]
  refine ⟨by rw [hdir, norm_sqrtL2_sq hCm.aestronglyMeasurable hC0 hCi], ?_⟩
  have hC2 : MemLp (S.bs (S.C j)) 2 volume := by
    refine (memLp_two_iff_integrable_sq hCm.aestronglyMeasurable).2 ?_
    refine (hCi.const_mul B).mono' (hCm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right (hCB y) (hC0 y)
  have hdens : MemLp (dens (S.bs (S.C j))) 2 volume := by
    convert hC2.mul_const (mass (S.bs (S.C j)))⁻¹ using 1
    funext y; rw [dens, div_eq_mul_inv]
  rw [hw]
  refine Lp.ext ?_
  have hcd : (S.coreDens j : Plane → ℝ) =ᵐ[volume] dens (S.bs (S.C j)) := by
    rw [coreDens, LTFixedRank.toL2Fun, dite_eq_left hdens]; exact hdens.coeFn_toLp
  filter_upwards [coeFn_mulSqrt hCm hCB (S.coreDir j), hdir ▸ sqrtL2_ae_eq
    hCm.aestronglyMeasurable hC0 hCi, Lp.coeFn_smul (mass (S.bs (S.C j))) (S.coreDens j),
    hcd] with y h1 h2 h3 h4
  rw [h1, h2, h3, Pi.smul_apply, h4, dens, smul_eq_mul, Real.mul_self_sqrt (hC0 y),
    mul_div_cancel₀ _ hm.ne']

open Classical in
/-- On the graph `m_j c_j = −(Γ⁻¹a)_j` the band form is at most the reduced form. -/
theorem bandSrcForm_le_fastRedForm (hS : S.PiecesOK) (hg : 0 < S.g)
    (hm : ∀ j ∈ S.fast, 0 < mass (S.bs (S.C j))) (x : ℝ) (f : BandSrc ι)
    (hf : (fun j : S.fast => mass (S.bs (S.C j)) * S.coreCoef j f) =
      -((S.fastGram x)⁻¹ *ᵥ S.fastA x (S.fastProj f))) :
    S.bandSrcForm x f f ≤ S.fastRedForm x f f := by
  have hcore := fun j : S.fast => fast_core hS j.2 (hm j j.2)
  have hm0 : ∀ j : S.fast, mass (S.bs (S.C j)) ≠ 0 := fun j => (hm j j.2).ne'
  obtain ⟨σ, hσ⟩ : ∃ σ : BandSrc ι,
      σ = ∑ j : S.fast, S.coreCoef j f • inW (j : ι) (S.coreDir j) := ⟨_, rfl⟩
  obtain ⟨f', hf'⟩ : ∃ f', f' = S.fastProj f := ⟨_, rfl⟩
  have hdec : f = f' + σ := by rw [hf', fastProj_apply, hσ]; abel
  have hpWσ : ∀ j : S.fast, pW σ j = S.coreCoef j f • S.coreDir j := by
    intro j
    rw [hσ, map_sum, Finset.sum_apply, Fintype.sum_eq_single j fun l hl => ?_]
    · rw [map_smul, pW_inW, Pi.smul_apply, Pi.single_eq_same]
    · rw [map_smul, pW_inW, Pi.smul_apply,
        Pi.single_eq_of_ne (fun h => hl (Subtype.ext h.symm)), smul_zero]
  have hinner : ∀ (g : BandSrc ι) (j : S.fast),
      ⟪S.coreDir j, pW g j⟫_ℝ = mass (S.bs (S.C j)) * S.coreCoef j g := by
    intro g j; rw [coreCoef_apply, mul_inv_cancel_left₀ (hm0 j)]
  have hcoefσ : ∀ j : S.fast, S.coreCoef j σ = S.coreCoef j f := by
    intro j
    rw [coreCoef_apply, hpWσ, real_inner_smul_right, real_inner_self_eq_norm_sq, (hcore j).1,
      ← mul_assoc, mul_comm _ (S.coreCoef _ f), mul_assoc, inv_mul_cancel₀ (hm0 j), mul_one]
  have hcoef : ∀ j : S.fast, S.coreCoef j f' = 0 := by
    intro j
    rw [show f' = f - σ by rw [hdec]; abel, map_sub, hcoefσ, sub_self]
  have hσg : ∀ g : BandSrc ι, pen σ g =
      ∑ j : S.fast, S.coreCoef j f * (mass (S.bs (S.C j)) * S.coreCoef j g) := by
    intro g
    rw [hσ, map_sum, LinearMap.sum_apply]
    simp only [map_smul, LinearMap.smul_apply, pen_inW, hinner, smul_eq_mul]
  have hpen : pen f f = pen f' f' +
      ∑ j : S.fast, mass (S.bs (S.C j)) * S.coreCoef j f ^ 2 := by
    conv_lhs => rw [hdec]
    simp only [map_add, LinearMap.add_apply]
    rw [pen_comm f' σ, hσg f', hσg σ]
    simp only [hcoef, hcoefσ, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  obtain ⟨β, hβ⟩ : ∃ β : S.fast → ℝ,
      β = fun j : S.fast => mass (S.bs (S.C j)) * S.coreCoef j f := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = S.fastA x f' := ⟨_, rfl⟩
  obtain ⟨Mm, hMm⟩ : ∃ Mm : Matrix S.fast S.fast ℝ,
      Mm = Matrix.of fun j l => ⟪S.coreDens j.1, resolventL x (S.coreDens l.1)⟫_ℝ := ⟨_, rfl⟩
  have hsrc : S.srcMap f = S.srcMap f' + ∑ j : S.fast, β j • S.coreDens j := by
    conv_lhs => rw [hdec]
    rw [map_add, hσ, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, srcMap_inW, (hcore j).2, smul_smul, hβ, mul_comm]
  have hG : ⟪S.srcMap f, resolventL x (S.srcMap f)⟫_ℝ =
      ⟪S.srcMap f', resolventL x (S.srcMap f')⟫_ℝ + 2 * (β ⬝ᵥ a) + β ⬝ᵥ (Mm *ᵥ β) := by
    have h1 : ⟪∑ j : S.fast, β j • S.coreDens j, resolventL x (S.srcMap f')⟫_ℝ = β ⬝ᵥ a := by
      simp [sum_inner, real_inner_smul_left, dotProduct, ha, fastA, hβ]
    have h2 : ⟪S.srcMap f', resolventL x (∑ j : S.fast, β j • S.coreDens j)⟫_ℝ = β ⬝ᵥ a := by
      rw [← inner_resolventL_comm, real_inner_comm, h1]
    have h3 : ⟪∑ j : S.fast, β j • S.coreDens j,
        resolventL x (∑ j : S.fast, β j • S.coreDens j)⟫_ℝ = β ⬝ᵥ (Mm *ᵥ β) := by
      simp only [dotProduct, mulVec]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [real_inner_smul_left, map_sum, _root_.inner_sum]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_smul, real_inner_smul_right, hMm, Matrix.of_apply]
      ring
    rw [hsrc, map_add, inner_add_left, inner_add_right, inner_add_right, h1, h2, h3]
    ring
  have hMT : Mmᵀ = Mm := by
    ext j l
    simp only [hMm, transpose_apply, Matrix.of_apply]
    rw [← inner_resolventL_comm, real_inner_comm]
  have hΓ : S.fastGram x = S.g⁻¹ • (1 : Matrix S.fast S.fast ℝ) + Mm := by rw [hMm]; rfl
  have hschur := schur_value hMT (t := S.g⁻¹) (a := a) (β := β) (by rw [← hΓ, hβ, hf, ha, hf'])
  rw [← hΓ] at hschur
  have hββ : 0 ≤ β ⬝ᵥ β := Finset.sum_nonneg fun j _ => mul_self_nonneg _
  have hmc : 0 ≤ ∑ j : S.fast, mass (S.bs (S.C j)) * S.coreCoef j f ^ 2 :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hm j j.2).le (sq_nonneg _)
  have hgβ := mul_nonneg (inv_pos.2 hg).le hββ
  subst ha hf'
  have hD : ⟪S.srcMap f, resolventL x (S.srcMap f)⟫_ℝ - pen f f ≤
      ⟪S.srcMap (S.fastProj f), resolventL x (S.srcMap (S.fastProj f))⟫_ℝ -
        S.fastA x (S.fastProj f) ⬝ᵥ ((S.fastGram x)⁻¹ *ᵥ S.fastA x (S.fastProj f)) -
          pen (S.fastProj f) (S.fastProj f) := by
    linarith
  calc S.bandSrcForm x f f = _ := bandSrcForm_apply S x f f
    _ ≤ _ := mul_le_mul_of_nonneg_left hD (by positivity)
    _ = S.fastRedForm x f f := (fastRedForm_apply S x f).symm

open Classical in
/-- **One restriction per fast site** (lines 1531–1535). -/
theorem formIndex_bandSrcForm_le_fast (hS : S.PiecesOK) (hg : 0 < S.g)
    (hm : ∀ j ∈ S.fast, 0 < mass (S.bs (S.C j))) (x : ℝ) :
    formIndex (Ioi 0) (S.bandSrcForm x) ≤
      S.fast.card + formIndex (Ioi 0) (S.fastRedForm x) := by
  let L : BandSrc ι →ₗ[ℝ] S.fast → ℝ :=
    LinearMap.pi (fun j : S.fast => mass (S.bs (S.C j)) • S.coreCoef j) +
      (S.fastGram x)⁻¹.mulVecLin ∘ₗ S.fastA x ∘ₗ S.fastProj
  have h1 := formIndex_le_comp_add_finrank (R := Ioi 0) (S.bandSrcForm x)
    (LinearMap.ker L).subtype L (by rw [Submodule.range_subtype])
  have h2 : formIndex (Ioi 0) ((S.bandSrcForm x).compl₁₂ (LinearMap.ker L).subtype
      (LinearMap.ker L).subtype) ≤ formIndex (Ioi 0) (S.fastRedForm x) := by
    refine formIndex_le_of_le_comp (fun a (ha : 0 < a) b hab => (lt_of_lt_of_le ha hab : 0 < b))
      (LinearMap.ker L).subtype (fun y hy _ => by simpa using hy) fun y => ?_
    rw [LinearMap.compl₁₂_apply]
    refine bandSrcForm_le_fastRedForm hS hg hm x y ?_
    have hy : L y = 0 := y.2
    refine eq_neg_of_add_eq_zero_left (Eq.trans ?_ hy)
    rfl
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h1
  calc formIndex (Ioi 0) (S.bandSrcForm x)
      ≤ formIndex (Ioi 0) (S.fastRedForm x) + S.fast.card := h1.trans (by gcongr)
    _ = _ := add_comm _ _

end BandSites

end LTSmallExp.Comparison
