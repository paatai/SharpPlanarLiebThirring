import LTSmallExp.Comparison.Reduction.BandFormsDefs
import LTSmallExp.Comparison.Reduction.Squares.Woodbury

/-!
# Completing the squares: the reduced form against a field

(paper, lines 1531–1543.) For the band form after one restriction per fast site, the Schur
complement in Woodbury form (`Squares.schur_eq`) and completing the square for every piece give,
for some `w ∈ H¹` and the field `V` of the main source `s_main` (`BandSites.mainSrc`),

`fastRedForm f f ≤ mainEnergy f + 2π(−‖V − w‖_k² − g Σ_j (A_j w)² + Σ_fast ∫C_j (w − A_j w)²
  + Σ_fast ∫σ_j w² + Σ_{a_j > 100K} ∫D_j w²)`,

where `A_j w = ⟪μ_j⁰, w⟫` is the mean of `w` against the density of the fast core `C_j` (all in
band units). The fast neutral inputs `h_j ⊥ √C_j` pay `∫C_j (w − A_j w)² = m_j Var_{μ_j⁰} w`, the
fast tails and the very fast inner pieces `∫P w²`, and the main inputs combine with `−‖w‖_k²` to
`⟪s_main, G s_main⟫ − ‖V − w‖_k²` (`fastRedForm_le_of_field`).
-/

open MeasureTheory Matrix Set
open scoped InnerProductSpace

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L2 H1 toL2 toL2Fun innerU)

namespace BandSrc

variable {ι : Type*} [Fintype ι]

theorem pen_self (f : BandSrc ι) :
    pen f f = ∑ i, ‖pW f i‖ ^ 2 + ∑ i, ‖pT f i‖ ^ 2 + ∑ j, ‖pI f j‖ ^ 2 + ‖pM f‖ ^ 2 +
      ‖pR f‖ ^ 2 := by
  simp only [pen, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.compl₁₂_apply, innerₗ_apply_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    real_inner_self_eq_norm_sq]

omit [Fintype ι] in
theorem pW_inW_eq_single [DecidableEq ι] (j : ι) (v : L2) : pW (inW j v) = Pi.single j v := rfl

omit [Fintype ι] in
theorem pT_inW_eq_zero [DecidableEq ι] (j : ι) (v : L2) : pT (inW j v) = 0 := rfl

omit [Fintype ι] in
theorem pI_inW_eq_zero [DecidableEq ι] (j : ι) (v : L2) : pI (inW j v) = 0 := rfl

omit [Fintype ι] in
theorem pM_inW_eq_zero [DecidableEq ι] (j : ι) (v : L2) : pM (inW j v) = 0 := rfl

omit [Fintype ι] in
theorem pR_inW_eq_zero [DecidableEq ι] (j : ι) (v : L2) : pR (inW j v) = 0 := rfl

end BandSrc

namespace BandSites

variable {ι : Type*} [Fintype ι] (S : BandSites ι)

theorem srcMap_eq_sum (f : BandSrc ι) :
    S.srcMap f = ∑ i, mulSqrt (S.wellPiece i) (BandSrc.pW f i) +
      ∑ i, mulSqrt (S.tailPiece i) (BandSrc.pT f i) +
      ∑ j, mulSqrt (S.vfPiece j) (BandSrc.pI f j) + mulSqrt S.midPiece (BandSrc.pM f) +
      mulSqrt S.resPiece (BandSrc.pR f) := by
  simp only [srcMap, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, LinearMap.proj_apply]

omit [Fintype ι] in
open Classical in
theorem fastProj_eq_sub (f : BandSrc ι) :
    S.fastProj f = f - ∑ j ∈ S.fast, S.coreCoef j f • BandSrc.inW j (S.coreDir j) := by
  simp only [fastProj, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.sum_apply,
    LinearMap.smulRight_apply]

omit [Fintype ι] in
open Classical in
theorem pW_fastProj (f : BandSrc ι) (i : ι) :
    BandSrc.pW (S.fastProj f) i =
      BandSrc.pW f i - if i ∈ S.fast then S.coreCoef i f • S.coreDir i else 0 := by
  rw [S.fastProj_eq_sub, map_sub, map_sum]
  simp only [map_smul, BandSrc.pW_inW_eq_single, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
    Pi.single_apply, smul_ite, smul_zero]
  rw [Finset.sum_ite_eq]

omit [Fintype ι] in
theorem pT_fastProj (f : BandSrc ι) : BandSrc.pT (S.fastProj f) = BandSrc.pT f := by
  classical
  rw [S.fastProj_eq_sub, map_sub, map_sum]
  simp only [map_smul, BandSrc.pT_inW_eq_zero, smul_zero, Finset.sum_const_zero, sub_zero]

omit [Fintype ι] in
theorem pI_fastProj (f : BandSrc ι) : BandSrc.pI (S.fastProj f) = BandSrc.pI f := by
  classical
  rw [S.fastProj_eq_sub, map_sub, map_sum]
  simp only [map_smul, BandSrc.pI_inW_eq_zero, smul_zero, Finset.sum_const_zero, sub_zero]

omit [Fintype ι] in
theorem pM_fastProj (f : BandSrc ι) : BandSrc.pM (S.fastProj f) = BandSrc.pM f := by
  classical
  rw [S.fastProj_eq_sub, map_sub, map_sum]
  simp only [map_smul, BandSrc.pM_inW_eq_zero, smul_zero, Finset.sum_const_zero, sub_zero]

omit [Fintype ι] in
theorem pR_fastProj (f : BandSrc ι) : BandSrc.pR (S.fastProj f) = BandSrc.pR f := by
  classical
  rw [S.fastProj_eq_sub, map_sub, map_sum]
  simp only [map_smul, BandSrc.pR_inW_eq_zero, smul_zero, Finset.sum_const_zero, sub_zero]

/-! ### Bounds of the pieces -/

namespace PiecesOK

variable {S}

theorem pieceSum_ge_well (hS : S.PiecesOK) (i : ι) (y : Plane) :
    S.wellPiece i y ≤ S.pieceSum y := by
  have h1 : S.wellPiece i y ≤ ∑ i, S.wellPiece i y :=
    Finset.single_le_sum (fun j _ => hS.nonneg_well j y) (Finset.mem_univ i)
  have h2 : 0 ≤ ∑ i, S.tailPiece i y := Finset.sum_nonneg fun j _ => hS.nonneg_tail j y
  have h3 : 0 ≤ ∑ j, S.vfPiece j y := Finset.sum_nonneg fun j _ => hS.nonneg_vf j y
  have h4 := hS.nonneg_mid y
  have h5 := hS.nonneg_res y
  simp only [pieceSum]
  linarith

theorem pieceSum_ge_tail (hS : S.PiecesOK) (i : ι) (y : Plane) :
    S.tailPiece i y ≤ S.pieceSum y := by
  have h1 : 0 ≤ ∑ i, S.wellPiece i y := Finset.sum_nonneg fun j _ => hS.nonneg_well j y
  have h2 : S.tailPiece i y ≤ ∑ i, S.tailPiece i y :=
    Finset.single_le_sum (fun j _ => hS.nonneg_tail j y) (Finset.mem_univ i)
  have h3 : 0 ≤ ∑ j, S.vfPiece j y := Finset.sum_nonneg fun j _ => hS.nonneg_vf j y
  have h4 := hS.nonneg_mid y
  have h5 := hS.nonneg_res y
  simp only [pieceSum]
  linarith

theorem pieceSum_ge_vf (hS : S.PiecesOK) (j : ι) (y : Plane) :
    S.vfPiece j y ≤ S.pieceSum y := by
  have h1 : 0 ≤ ∑ i, S.wellPiece i y := Finset.sum_nonneg fun j _ => hS.nonneg_well j y
  have h2 : 0 ≤ ∑ i, S.tailPiece i y := Finset.sum_nonneg fun j _ => hS.nonneg_tail j y
  have h3 : S.vfPiece j y ≤ ∑ j, S.vfPiece j y :=
    Finset.single_le_sum (fun j _ => hS.nonneg_vf j y) (Finset.mem_univ j)
  have h4 := hS.nonneg_mid y
  have h5 := hS.nonneg_res y
  simp only [pieceSum]
  linarith

theorem pieceSum_ge_mid (hS : S.PiecesOK) (y : Plane) : S.midPiece y ≤ S.pieceSum y := by
  have h1 : 0 ≤ ∑ i, S.wellPiece i y := Finset.sum_nonneg fun j _ => hS.nonneg_well j y
  have h2 : 0 ≤ ∑ i, S.tailPiece i y := Finset.sum_nonneg fun j _ => hS.nonneg_tail j y
  have h3 : 0 ≤ ∑ j, S.vfPiece j y := Finset.sum_nonneg fun j _ => hS.nonneg_vf j y
  have h5 := hS.nonneg_res y
  simp only [pieceSum]
  linarith

theorem pieceSum_ge_res (hS : S.PiecesOK) (y : Plane) : S.resPiece y ≤ S.pieceSum y := by
  have h1 : 0 ≤ ∑ i, S.wellPiece i y := Finset.sum_nonneg fun j _ => hS.nonneg_well j y
  have h2 : 0 ≤ ∑ i, S.tailPiece i y := Finset.sum_nonneg fun j _ => hS.nonneg_tail j y
  have h3 : 0 ≤ ∑ j, S.vfPiece j y := Finset.sum_nonneg fun j _ => hS.nonneg_vf j y
  have h4 := hS.nonneg_mid y
  simp only [pieceSum]
  linarith

theorem bdd_well (hS : S.PiecesOK) (i : ι) : ∃ B, ∀ y, S.wellPiece i y ≤ B :=
  hS.bdd.imp fun _ hB y => (hS.pieceSum_ge_well i y).trans (hB y)

theorem bdd_tail (hS : S.PiecesOK) (i : ι) : ∃ B, ∀ y, S.tailPiece i y ≤ B :=
  hS.bdd.imp fun _ hB y => (hS.pieceSum_ge_tail i y).trans (hB y)

theorem bdd_vf (hS : S.PiecesOK) (j : ι) : ∃ B, ∀ y, S.vfPiece j y ≤ B :=
  hS.bdd.imp fun _ hB y => (hS.pieceSum_ge_vf j y).trans (hB y)

theorem bdd_mid (hS : S.PiecesOK) : ∃ B, ∀ y, S.midPiece y ≤ B :=
  hS.bdd.imp fun _ hB y => (hS.pieceSum_ge_mid y).trans (hB y)

theorem bdd_res (hS : S.PiecesOK) : ∃ B, ∀ y, S.resPiece y ≤ B :=
  hS.bdd.imp fun _ hB y => (hS.pieceSum_ge_res y).trans (hB y)

end PiecesOK

/-! ### The fast neutral inputs -/

omit [Fintype ι] in
/-- The neutral part of a fast core input is orthogonal to `√C_j`. -/
theorem inner_coreDir_neutral (j : ι) (hCi : Integrable (S.bs (S.C j)))
    (hC0 : ∀ y, 0 ≤ S.bs (S.C j) y) (hCm : Measurable (S.bs (S.C j))) (f : BandSrc ι) :
    ⟪S.coreDir j, BandSrc.pW f j - S.coreCoef j f • S.coreDir j⟫_ℝ = 0 := by
  have hd : MemLp (fun y => Real.sqrt (S.bs (S.C j) y)) 2 volume := by
    rw [memLp_two_iff_integrable_sq hCm.sqrt.aestronglyMeasurable]
    refine hCi.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [Real.sq_sqrt (hC0 y)]
  have hdf : (S.coreDir j : Plane → ℝ) =ᵐ[volume] fun y => Real.sqrt (S.bs (S.C j) y) := by
    rw [coreDir, LTFixedRank.toL2Fun, dite_eq_left_of_eq_true (eq_true hd)]
    exact MemLp.coeFn_toLp hd
  have hnorm : ‖S.coreDir j‖ ^ 2 = mass (S.bs (S.C j)) := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def, mass]
    refine integral_congr_ae ?_
    filter_upwards [hdf] with y hy
    simp only [hy, inner, RCLike.re_to_real, star_trivial]
    rw [← sq, Real.sq_sqrt (hC0 y)]
  have hcoef : S.coreCoef j f = (mass (S.bs (S.C j)))⁻¹ * ⟪S.coreDir j, BandSrc.pW f j⟫_ℝ := by
    simp only [coreCoef, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      innerₗ_apply_apply, smul_eq_mul]
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hnorm, hcoef]
  by_cases hm : mass (S.bs (S.C j)) = 0
  · have h0 : S.coreDir j = 0 := by
      have h2 : ‖S.coreDir j‖ ^ 2 = 0 := by rw [hnorm, hm]
      exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)
    rw [h0, inner_zero_left, hm]
    ring
  · field_simp
    ring

/-! ### The reduced form against a field -/

open Classical in
/-- **The reduced form against a field** (lines 1531–1543): for the field `V` of the main source
there is `w ∈ H¹` with
`fastRedForm f f ≤ mainEnergy f + 2π(−‖V − w‖_k² − g Σ_j (A_j w)² + Σ_fast ∫C_j (w − A_j w)²
  + Σ_fast ∫σ_j w² + Σ_{a_j > 100K} ∫D_j w²)`. -/
theorem fastRedForm_le_of_field (hS : S.PiecesOK) (hg : 0 < S.g)
    (hpart : S.active ∪ S.slow = Finset.univ.filter fun i => i ∉ S.fast)
    (hCi : ∀ j ∈ S.fast, Integrable (S.bs (S.C j))) (x : ℝ) (f : BandSrc ι) {V : H1}
    (hV : toL2 V = resolventL x (S.mainSrc f))
    (hVv : ∀ v : H1, innerU (Real.exp x) V v = ⟪S.mainSrc f, toL2 v⟫_ℝ) :
    ∃ w : H1, S.fastRedForm x f f ≤ S.mainEnergy x f + 2 * Real.pi *
      (-innerU (Real.exp x) (V - w) (V - w) -
        S.g * (∑ j : S.fast, ⟪S.coreDens j.1, toL2 w⟫_ℝ ^ 2) +
        (∑ j ∈ S.fast, ∫ y, S.bs (S.C j) y * (toL2 w y - ⟪S.coreDens j, toL2 w⟫_ℝ) ^ 2) +
        (∑ j ∈ S.fast, ∫ y, S.bs (S.σ j) y * toL2 w y ^ 2) +
        ∑ j ∈ S.veryFast, ∫ y, S.bs (S.Din j) y * toL2 w y ^ 2) := by
  set k := Real.exp x with hk_def
  have hk : 0 < k := Real.exp_pos x
  set f' := S.fastProj f with hf'
  set s := S.srcMap f' with hs
  obtain ⟨w, hw⟩ := Squares.schur_eq (k := k) (g := S.g) hk hg (fun j : S.fast => S.coreDens j.1) s
  refine ⟨w, ?_⟩
  set u := toL2 w with hu
  have hred : S.fastRedForm x f f = 2 * Real.pi * (⟪s, LTFixedRank.resolvent 0 k s⟫_ℝ -
      (fun j : S.fast => ⟪S.coreDens j.1, LTFixedRank.resolvent 0 k s⟫_ℝ) ⬝ᵥ
        ((Squares.gram k S.g fun j : S.fast => S.coreDens j.1)⁻¹ *ᵥ
          fun j : S.fast => ⟪S.coreDens j.1, LTFixedRank.resolvent 0 k s⟫_ℝ) -
      BandSrc.pen f' f') := by
    simp only [fastRedForm, LinearMap.compl₁₂_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      innerₗ_apply_apply, LinearMap.comp_apply, Matrix.toBilin'_apply', smul_eq_mul]
    rfl
  rw [hred, hw]
  -- the pieces of `2⟪s, w⟫ − ‖f'‖²`
  have hwell : ∀ i, 2 * ⟪mulSqrt (S.wellPiece i) (BandSrc.pW f' i), u⟫_ℝ -
      ‖BandSrc.pW f' i‖ ^ 2 ≤
        if i ∈ S.fast then ∫ y, S.bs (S.C i) y * (u y - ⟪S.coreDens i, u⟫_ℝ) ^ 2
        else 2 * ⟪mulSqrt (S.bs (S.Y i)) (BandSrc.pW f i), u⟫_ℝ - ‖BandSrc.pW f i‖ ^ 2 := by
    intro i
    rw [hf', S.pW_fastProj]
    by_cases hi : i ∈ S.fast
    · have hP : S.wellPiece i = S.bs (S.C i) := by simp [wellPiece, hi]
      have hPm := hS.meas_well i
      have hP0 := hS.nonneg_well i
      have hPb := hS.bdd_well i
      rw [hP] at hPm hP0 hPb
      simp only [hi, ↓reduceIte, hP]
      exact Squares.two_inner_mulSqrt_sub_le_of_orth hPm hP0 hPb (hCi i hi) _ u _
        (S.inner_coreDir_neutral i (hCi i hi) hP0 hPm f)
    · have hP : S.wellPiece i = S.bs (S.Y i) := by simp [wellPiece, hi]
      simp only [hi, ↓reduceIte, sub_zero, hP, le_refl]
  have htail : ∀ i, 2 * ⟪mulSqrt (S.tailPiece i) (BandSrc.pT f' i), u⟫_ℝ -
      ‖BandSrc.pT f' i‖ ^ 2 ≤ if i ∈ S.fast then ∫ y, S.bs (S.σ i) y * u y ^ 2 else 0 := by
    intro i
    have h := Squares.two_inner_mulSqrt_sub_le (hS.meas_tail i) (hS.nonneg_tail i)
      (hS.bdd_tail i) (BandSrc.pT f' i) u
    refine h.trans_eq ?_
    by_cases hi : i ∈ S.fast
    · simp [tailPiece, hi]
    · simp [tailPiece, hi]
  have hvf : ∀ j, 2 * ⟪mulSqrt (S.vfPiece j) (BandSrc.pI f' j), u⟫_ℝ -
      ‖BandSrc.pI f' j‖ ^ 2 ≤ if j ∈ S.veryFast then ∫ y, S.bs (S.Din j) y * u y ^ 2 else 0 := by
    intro j
    have h := Squares.two_inner_mulSqrt_sub_le (hS.meas_vf j) (hS.nonneg_vf j)
      (hS.bdd_vf j) (BandSrc.pI f' j) u
    refine h.trans_eq ?_
    by_cases hj : j ∈ S.veryFast
    · simp [vfPiece, hj]
    · simp [vfPiece, hj]
  -- the sum over the well inputs
  have hwellsum : ∑ i, (2 * ⟪mulSqrt (S.wellPiece i) (BandSrc.pW f' i), u⟫_ℝ -
      ‖BandSrc.pW f' i‖ ^ 2) ≤
        (∑ j ∈ S.fast, ∫ y, S.bs (S.C j) y * (u y - ⟪S.coreDens j, u⟫_ℝ) ^ 2) +
        ∑ i ∈ S.active ∪ S.slow,
          (2 * ⟪mulSqrt (S.bs (S.Y i)) (BandSrc.pW f i), u⟫_ℝ - ‖BandSrc.pW f i‖ ^ 2) := by
    refine (Finset.sum_le_sum fun i _ => hwell i).trans_eq ?_
    rw [Finset.sum_ite, hpart]
    congr 1
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  have htailsum : ∑ i, (2 * ⟪mulSqrt (S.tailPiece i) (BandSrc.pT f' i), u⟫_ℝ -
      ‖BandSrc.pT f' i‖ ^ 2) ≤ ∑ j ∈ S.fast, ∫ y, S.bs (S.σ j) y * u y ^ 2 := by
    refine (Finset.sum_le_sum fun i _ => htail i).trans_eq ?_
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hvfsum : ∑ j, (2 * ⟪mulSqrt (S.vfPiece j) (BandSrc.pI f' j), u⟫_ℝ -
      ‖BandSrc.pI f' j‖ ^ 2) ≤ ∑ j ∈ S.veryFast, ∫ y, S.bs (S.Din j) y * u y ^ 2 := by
    refine (Finset.sum_le_sum fun i _ => hvf i).trans_eq ?_
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  -- `2⟪s, w⟫ − ‖f'‖²` in pieces
  have hsplit : 2 * ⟪s, u⟫_ℝ - BandSrc.pen f' f' =
      ∑ i, (2 * ⟪mulSqrt (S.wellPiece i) (BandSrc.pW f' i), u⟫_ℝ - ‖BandSrc.pW f' i‖ ^ 2) +
      ∑ i, (2 * ⟪mulSqrt (S.tailPiece i) (BandSrc.pT f' i), u⟫_ℝ - ‖BandSrc.pT f' i‖ ^ 2) +
      ∑ j, (2 * ⟪mulSqrt (S.vfPiece j) (BandSrc.pI f' j), u⟫_ℝ - ‖BandSrc.pI f' j‖ ^ 2) +
      (2 * ⟪mulSqrt S.midPiece (BandSrc.pM f), u⟫_ℝ - ‖BandSrc.pM f‖ ^ 2) +
      (2 * ⟪mulSqrt S.resPiece (BandSrc.pR f), u⟫_ℝ - ‖BandSrc.pR f‖ ^ 2) := by
    rw [hs, S.srcMap_eq_sum, BandSrc.pen_self, S.pM_fastProj, S.pR_fastProj]
    simp only [inner_add_left, sum_inner, Finset.sum_sub_distrib, Finset.mul_sum, mul_add]
    ring
  have hmainsplit : 2 * ⟪S.mainSrc f, u⟫_ℝ - S.mainPen f =
      ∑ i ∈ S.active ∪ S.slow,
        (2 * ⟪mulSqrt (S.bs (S.Y i)) (BandSrc.pW f i), u⟫_ℝ - ‖BandSrc.pW f i‖ ^ 2) +
      (2 * ⟪mulSqrt S.midPiece (BandSrc.pM f), u⟫_ℝ - ‖BandSrc.pM f‖ ^ 2) +
      (2 * ⟪mulSqrt S.resPiece (BandSrc.pR f), u⟫_ℝ - ‖BandSrc.pR f‖ ^ 2) := by
    simp only [mainSrc, mainPen, inner_add_left, sum_inner, Finset.sum_sub_distrib,
      Finset.mul_sum, mul_add]
    ring
  have hmain := Squares.two_inner_sub_innerU (k := k) hV hVv w
  have hpi : 0 < 2 * Real.pi := by positivity
  have hE : S.mainEnergy x f = 2 * Real.pi * (⟪S.mainSrc f, resolventL x (S.mainSrc f)⟫_ℝ -
      S.mainPen f) := rfl
  have hRL : resolventL x (S.mainSrc f) = LTFixedRank.resolvent 0 k (S.mainSrc f) := rfl
  rw [hE, hRL]
  rw [← hu] at hmain
  have key : 2 * ⟪s, u⟫_ℝ - innerU k w w - S.g * (∑ j : S.fast, ⟪S.coreDens j.1, u⟫_ℝ ^ 2) -
      BandSrc.pen f' f' ≤ (⟪S.mainSrc f, LTFixedRank.resolvent 0 k (S.mainSrc f)⟫_ℝ -
        S.mainPen f) + (-innerU k (V - w) (V - w) -
        S.g * (∑ j : S.fast, ⟪S.coreDens j.1, u⟫_ℝ ^ 2) +
        (∑ j ∈ S.fast, ∫ y, S.bs (S.C j) y * (u y - ⟪S.coreDens j, u⟫_ℝ) ^ 2) +
        (∑ j ∈ S.fast, ∫ y, S.bs (S.σ j) y * u y ^ 2) +
        ∑ j ∈ S.veryFast, ∫ y, S.bs (S.Din j) y * u y ^ 2) := by
    linarith
  have h2 := mul_le_mul_of_nonneg_left key hpi.le
  linarith
