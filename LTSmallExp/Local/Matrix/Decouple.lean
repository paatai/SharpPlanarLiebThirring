import LTSmallExp.Local.Matrix.TraceLog
import LTSmallExp.Local.Matrix.Contour
import LTSmallExp.Local.Matrix.StripSchur
import LTSmallExp.Local.Matrix.StripIndex

/-!
# Tools for the decoupling of a split (paper, lines 612–616 and 637–639)

For a split `ι = S ∪ Sᶜ` let `M_d` be the diagonal blocks of a complex symmetric matrix `M` with
`Im M ≤ −c < 0`, and `K = M − M_d` the cross blocks. The trace-log difference
`f = tr log M − tr log M_S − tr log M_{Sᶜ} = logDet M − logDet M_d` is
`∫₀¹ tr((M_d + tK)⁻¹K) dt`, and each integrand is at most `2 √(min(|S|, |Sᶜ|)) ‖K_{S Sᶜ}‖_HS / c`:
the trace pairs the cross block of `(M_d + tK)⁻¹` with that of `K`, and the cross block of the
inverse has Hilbert–Schmidt norm at most `√(min(|S|, |Sᶜ|))/c` because the columns of the
inverse of a matrix with `Im ≤ −c` have norm at most `1/c`.

* `dkr_eq_integral_log`: `∫_{(a,b]} f d(k^ρ) = ∫_{log a}^{log b} ρ e^{ρz} f(e^z) dz`.
* `sum_norm_sq_inv_mulVec_le`: `‖A⁻¹v‖ ≤ ‖v‖/c` for `Im A ≤ −c < 0`.
* `norm_trace_inv_mul_le`: the trace bound for cross-block perturbations.
* `blockDiag`, `logDet_blockDiag`, `norm_logDet_sub_blockDiag_le`: the diagonal blocks as a
  matrix on `ι`, additivity of `logDet` over them, and the size of `logDet M − logDet M_d`.
* `abs_posIdx_sub_subIdx_le`: by interlacing, `|n₊(X) − n₊(X_S) − n₊(X_{Sᶜ})| ≤ min(|S|, |Sᶜ|)`.
* `tendsto_im_logDet_split`: boundary values of `Im f`, `π (n₊(X) − n₊(X_S) − n₊(X_{Sᶜ}))`.
* `ae_det_ne_zero`: a holomorphic family of matrices on a strip, invertible at one point and real
  on the real axis, is invertible at almost every real point.
* `imNeg_markMatC_sub`: `Im (M(e^z) − P) ≤ −c (4/π) e^{2 Re z} Im z` on `0 ≤ Im z < π/4`,
  `Re z ≤ 1`, from the lower bound of (field).
-/

open MeasureTheory Filter Topology Set Complex Matrix
open scoped ComplexConjugate Real

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (besselK0 besselK0C)

namespace Decouple

/-! ### The change of variables `k = e^z` -/

/-- `∫_{(a,b]} f d(k^ρ) = ∫_{log a}^{log b} ρ e^{ρz} f(e^z) dz` for `0 < a ≤ b`. -/
theorem dkr_eq_integral_log (ρ : ℝ) (f : ℝ → ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    dkr ρ f a b = ∫ z in Real.log a..Real.log b, ρ * Real.exp (ρ * z) * f (Real.exp z) := by
  have hb : 0 < b := ha.trans_le hab
  have hle : Real.log a ≤ Real.log b := Real.log_le_log ha hab
  have himg : Real.exp '' Ioc (Real.log a) (Real.log b) = Ioc a b := by
    ext k
    constructor
    · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · calc a = Real.exp (Real.log a) := (Real.exp_log ha).symm
          _ < Real.exp z := Real.exp_lt_exp.2 hz1
      · calc Real.exp z ≤ Real.exp (Real.log b) := Real.exp_le_exp.2 hz2
          _ = b := Real.exp_log hb
    · rintro ⟨hk1, hk2⟩
      have hk : 0 < k := ha.trans hk1
      exact ⟨Real.log k, ⟨Real.log_lt_log ha hk1, Real.log_le_log hk hk2⟩, Real.exp_log hk⟩
  rw [dkr, ← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
    (fun z _ => (Real.hasDerivAt_exp z).hasDerivWithinAt) Real.exp_injective.injOn,
    intervalIntegral.integral_of_le hle]
  refine setIntegral_congr_fun measurableSet_Ioc fun z _ => ?_
  simp only [smul_eq_mul, abs_of_pos (Real.exp_pos z)]
  rw [Real.rpow_def_of_pos (Real.exp_pos z), Real.log_exp]
  have h : Real.exp z * Real.exp (z * (ρ - 1)) = Real.exp (ρ * z) := by
    rw [← Real.exp_add]; ring_nf
  linear_combination (f (Real.exp z) * ρ) * h

/-! ### Matrices with negative imaginary part -/

section ImNegTools

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `‖A⁻¹v‖ ≤ ‖v‖/c` for `Im A ≤ −c < 0`: with `w = A⁻¹v`,
`c ‖w‖² ≤ −Im ⟨w, Aw⟩ = −Im ⟨w, v⟩ ≤ ‖w‖ ‖v‖`. -/
theorem sum_norm_sq_inv_mulVec_le {A : Matrix n n ℂ} {c : ℝ} (hc : 0 < c) (hA : ImNeg c A)
    (v : n → ℂ) : ∑ i, ‖(A⁻¹ *ᵥ v) i‖ ^ 2 ≤ (∑ i, ‖v i‖ ^ 2) / c ^ 2 := by
  set w := A⁻¹ *ᵥ v with hw
  have hdet : IsUnit A.det := isUnit_iff_ne_zero.2 (hA.det_ne_zero hc)
  have hAw : A *ᵥ w = v := by
    rw [hw, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
  have h := hA w
  rw [hAw, TraceLog.re_dot_self_eq] at h
  have hT : -(star w ⬝ᵥ v).im ≤ ∑ i, ‖w i‖ * ‖v i‖ := by
    calc -(star w ⬝ᵥ v).im ≤ ‖star w ⬝ᵥ v‖ := by
          have := Complex.abs_im_le_norm (star w ⬝ᵥ v)
          linarith [neg_abs_le (star w ⬝ᵥ v).im]
      _ ≤ ∑ i, ‖star (w i) * v i‖ := norm_sum_le _ _
      _ = ∑ i, ‖w i‖ * ‖v i‖ := by simp
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖w i‖) (fun i => ‖v i‖)
  set Sw := ∑ i, ‖w i‖ ^ 2
  set Sv := ∑ i, ‖v i‖ ^ 2
  set T := ∑ i, ‖w i‖ * ‖v i‖
  have hSw : 0 ≤ Sw := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hSv : 0 ≤ Sv := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h1 : c * Sw ≤ T := by linarith
  have h2 : (c * Sw) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [le_div_iff₀ (by positivity)]
  rcases hSw.eq_or_lt with h0 | h0
  · rw [← h0]; simpa using hSv
  · nlinarith

omit [DecidableEq n] in
/-- The segment between two matrices with `Im ≤ −c` stays in `Im ≤ −c`. -/
theorem imNeg_segment {A B : Matrix n n ℂ} {c : ℝ} (hA : ImNeg c A) (hB : ImNeg c B) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : ImNeg c (A + (t : ℂ) • (B - A)) := by
  have h := hA.add_smul hB ⟨ht0, ht1⟩
  rwa [show (1 - t) * c + t * c = c by ring] at h

/-- The cross-block trace bound: for `A` symmetric with `Im A ≤ −c < 0` and `K` symmetric and
supported on the cross blocks of the split `S ∪ Sᶜ`,
`|tr(A⁻¹K)| ≤ 2 √(min(|S|, |Sᶜ|)) ‖K_{S Sᶜ}‖_HS / c`. -/
theorem norm_trace_inv_mul_le {A K : Matrix n n ℂ} {c : ℝ} (hc : 0 < c) (hA : ImNeg c A)
    (hAs : Aᵀ = A) (S : Finset n) (hK : ∀ i j, (i ∈ S ↔ j ∈ S) → K i j = 0) (hKs : Kᵀ = K) :
    ‖(A⁻¹ * K).trace‖ ≤
      2 * Real.sqrt (min (S.card : ℝ) Sᶜ.card) *
        Real.sqrt (∑ i ∈ S, ∑ j ∈ Sᶜ, ‖K i j‖ ^ 2) / c := by
  set B := A⁻¹ with hBdef
  have hBs : ∀ i j, B i j = B j i := by
    have hBT : Bᵀ = B := by rw [hBdef, Matrix.transpose_nonsing_inv, hAs]
    intro i j
    have h := congrFun (congrFun hBT j) i
    rwa [Matrix.transpose_apply] at h
  have hKs' : ∀ i j, K i j = K j i := by
    intro i j
    have h := congrFun (congrFun hKs j) i
    rwa [Matrix.transpose_apply] at h
  have hcol : ∀ j, ∑ i, ‖B i j‖ ^ 2 ≤ 1 / c ^ 2 := by
    intro j
    have h := sum_norm_sq_inv_mulVec_le hc hA (Pi.single j 1)
    have h1 : ∀ i, (A⁻¹ *ᵥ Pi.single j (1 : ℂ)) i = B i j := by
      intro i
      rw [Matrix.mulVec_single_one]
      rfl
    have h2 : ∑ i, ‖(Pi.single j (1 : ℂ) : n → ℂ) i‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single j (fun i _ hij => by simp [hij]) (by simp)]
      simp
    simp only [h1, h2] at h
    exact h
  -- the trace pairs the cross blocks
  have htr : (B * K).trace = 2 * ∑ i ∈ S, ∑ j ∈ Sᶜ, B i j * K j i := by
    have hsplit : ∀ g : n → ℂ, ∑ i, g i = ∑ i ∈ S, g i + ∑ i ∈ Sᶜ, g i := fun g =>
      (Finset.sum_add_sum_compl S g).symm
    have hin : ∀ i ∈ S, ∑ j, B i j * K j i = ∑ j ∈ Sᶜ, B i j * K j i := by
      intro i hi
      rw [hsplit, Finset.sum_eq_zero (fun j hj => by
        rw [hK j i ⟨fun _ => hi, fun _ => hj⟩, mul_zero]), zero_add]
    have hout : ∀ i ∈ Sᶜ, ∑ j, B i j * K j i = ∑ j ∈ S, B i j * K j i := by
      intro i hi
      have hi' : i ∉ S := Finset.mem_compl.1 hi
      rw [hsplit, Finset.sum_eq_zero (s := Sᶜ) (fun j hj => by
        have hj' : j ∉ S := Finset.mem_compl.1 hj
        rw [hK j i ⟨fun h => absurd h hj', fun h => absurd h hi'⟩, mul_zero]), add_zero]
    have hswap : ∑ i ∈ Sᶜ, ∑ j ∈ S, B i j * K j i = ∑ i ∈ S, ∑ j ∈ Sᶜ, B i j * K j i := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hBs j i, hKs' i j]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [hsplit, Finset.sum_congr rfl hin, Finset.sum_congr rfl hout, hswap]
    ring
  -- Cauchy–Schwarz over the cross block
  have hBcross : ∑ i ∈ S, ∑ j ∈ Sᶜ, ‖B i j‖ ^ 2 ≤ min (S.card : ℝ) Sᶜ.card / c ^ 2 := by
    rw [← min_div_div_right (by positivity)]
    refine le_min ?_ ?_
    · calc ∑ i ∈ S, ∑ j ∈ Sᶜ, ‖B i j‖ ^ 2 ≤ ∑ i ∈ S, ∑ j, ‖B i j‖ ^ 2 :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.subset_univ _) fun j _ _ => sq_nonneg _
        _ = ∑ i ∈ S, ∑ j, ‖B j i‖ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [hBs]
        _ ≤ ∑ _i ∈ S, 1 / c ^ 2 := Finset.sum_le_sum fun i _ => hcol i
        _ = S.card / c ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    · calc ∑ i ∈ S, ∑ j ∈ Sᶜ, ‖B i j‖ ^ 2 = ∑ j ∈ Sᶜ, ∑ i ∈ S, ‖B i j‖ ^ 2 :=
            Finset.sum_comm
        _ ≤ ∑ j ∈ Sᶜ, ∑ i, ‖B i j‖ ^ 2 :=
            Finset.sum_le_sum fun j _ => Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.subset_univ _) fun i _ _ => sq_nonneg _
        _ ≤ ∑ _j ∈ Sᶜ, 1 / c ^ 2 := Finset.sum_le_sum fun j _ => hcol j
        _ = Sᶜ.card / c ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hprod : ∀ (F G : n → n → ℝ), ∑ i ∈ S, ∑ j ∈ Sᶜ, F i j * G i j ≤
      Real.sqrt (∑ i ∈ S, ∑ j ∈ Sᶜ, F i j ^ 2) * Real.sqrt (∑ i ∈ S, ∑ j ∈ Sᶜ, G i j ^ 2) := by
    intro F G
    have h := Real.sum_mul_le_sqrt_mul_sqrt (S ×ˢ Sᶜ) (fun p => F p.1 p.2) (fun p => G p.1 p.2)
    simpa only [Finset.sum_product] using h
  have hnorm : ‖∑ i ∈ S, ∑ j ∈ Sᶜ, B i j * K j i‖ ≤
      Real.sqrt (∑ i ∈ S, ∑ j ∈ Sᶜ, ‖B i j‖ ^ 2) *
        Real.sqrt (∑ i ∈ S, ∑ j ∈ Sᶜ, ‖K i j‖ ^ 2) := by
    calc ‖∑ i ∈ S, ∑ j ∈ Sᶜ, B i j * K j i‖ ≤ ∑ i ∈ S, ‖∑ j ∈ Sᶜ, B i j * K j i‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, ‖B i j‖ * ‖K i j‖ := by
          refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (le_of_eq ?_)
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [norm_mul, hKs' j i]
      _ ≤ _ := hprod (fun i j => ‖B i j‖) (fun i j => ‖K i j‖)
  have hsq : Real.sqrt (∑ i ∈ S, ∑ j ∈ Sᶜ, ‖B i j‖ ^ 2) ≤
      Real.sqrt (min (S.card : ℝ) Sᶜ.card) / c := by
    calc Real.sqrt (∑ i ∈ S, ∑ j ∈ Sᶜ, ‖B i j‖ ^ 2)
        ≤ Real.sqrt (min (S.card : ℝ) Sᶜ.card / c ^ 2) := Real.sqrt_le_sqrt hBcross
      _ = Real.sqrt (min (S.card : ℝ) Sᶜ.card) / c := by
          rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq hc.le]
  rw [htr, norm_mul, Complex.norm_two]
  have hK0 : 0 ≤ Real.sqrt (∑ i ∈ S, ∑ j ∈ Sᶜ, ‖K i j‖ ^ 2) := Real.sqrt_nonneg _
  calc 2 * ‖∑ i ∈ S, ∑ j ∈ Sᶜ, B i j * K j i‖
      ≤ 2 * (Real.sqrt (min (S.card : ℝ) Sᶜ.card) / c *
          Real.sqrt (∑ i ∈ S, ∑ j ∈ Sᶜ, ‖K i j‖ ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (hnorm.trans ?_) (by norm_num)
        exact mul_le_mul_of_nonneg_right hsq hK0
    _ = _ := by ring

end ImNegTools

/-! ### The diagonal blocks of a split -/

section Blocks

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The diagonal blocks of `M` for the split `S ∪ Sᶜ`, as a matrix on `ι`. -/
def blockDiag (M : Matrix ι ι ℂ) (S : Finset ι) : Matrix ι ι ℂ :=
  Matrix.of fun i j => if (i ∈ S ↔ j ∈ S) then M i j else 0

theorem blockDiag_eq_submatrix (M : Matrix ι ι ℂ) (S : Finset ι) :
    blockDiag M S = (decoupleMat M Finset.univ S).submatrix
      (Equiv.subtypeUnivEquiv Finset.mem_univ).symm
      (Equiv.subtypeUnivEquiv Finset.mem_univ).symm := by
  ext i j
  simp [blockDiag, decoupleMat]

theorem ImNeg.blockDiag {M : Matrix ι ι ℂ} {c : ℝ} (hM : ImNeg c M) (S : Finset ι) :
    ImNeg c (blockDiag M S) := by
  rw [blockDiag_eq_submatrix]
  exact (ImNeg.decoupleMat (hM.submatrix Subtype.val_injective)).submatrix
    (Equiv.subtypeUnivEquiv Finset.mem_univ).symm.injective

omit [Fintype ι] in
theorem transpose_blockDiag {M : Matrix ι ι ℂ} (hM : Mᵀ = M) (S : Finset ι) :
    (blockDiag M S)ᵀ = blockDiag M S := by
  ext i j
  have h : M j i = M i j := by
    have h' := congrFun (congrFun hM i) j
    rwa [Matrix.transpose_apply] at h'
  simp only [blockDiag, Matrix.transpose_apply, Matrix.of_apply, h]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]

/-- `logDet M_d = logDet M_S + logDet M_{Sᶜ}`. -/
theorem logDet_blockDiag {M : Matrix ι ι ℂ} {c : ℝ} (hc : 0 < c) (hM : ImNeg c M)
    (S : Finset ι) :
    logDet (blockDiag M S) = logDet (M.submatrix (Subtype.val : S → ι) Subtype.val) +
      logDet (M.submatrix (Subtype.val : ↥Sᶜ → ι) Subtype.val) := by
  have h := logDet_decoupleMat M (Finset.subset_univ S) hc (hM.submatrix Subtype.val_injective)
  rw [← Finset.compl_eq_univ_sdiff] at h
  rw [← h, blockDiag_eq_submatrix, ← Matrix.reindex_apply,
    logDet_reindex (Equiv.subtypeUnivEquiv Finset.mem_univ)]

/-- The size of the trace-log difference of a split: for `M` symmetric with `Im M ≤ −c < 0`,
`|logDet M − logDet M_d| ≤ 2 √(min(|S|, |Sᶜ|)) ‖M_{S Sᶜ}‖_HS / c`. -/
theorem norm_logDet_sub_blockDiag_le {M : Matrix ι ι ℂ} {c : ℝ} (hc : 0 < c) (hM : ImNeg c M)
    (hMs : Mᵀ = M) (S : Finset ι) :
    ‖logDet M - logDet (blockDiag M S)‖ ≤
      2 * Real.sqrt (min (S.card : ℝ) Sᶜ.card) *
        Real.sqrt (∑ i ∈ S, ∑ j ∈ Sᶜ, ‖M i j‖ ^ 2) / c := by
  have hd := ImNeg.blockDiag hM S
  rw [logDet_sub_logDet hc hd hM]
  set K := M - blockDiag M S with hKdef
  have hK : ∀ i j, (i ∈ S ↔ j ∈ S) → K i j = 0 := by
    intro i j h
    simp [hKdef, blockDiag, h]
  have hKs : Kᵀ = K := by
    rw [hKdef, Matrix.transpose_sub, hMs, transpose_blockDiag hMs]
  have hKcross : ∑ i ∈ S, ∑ j ∈ Sᶜ, ‖K i j‖ ^ 2 = ∑ i ∈ S, ∑ j ∈ Sᶜ, ‖M i j‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ∉ S := Finset.mem_compl.1 hj
    have : ¬(i ∈ S ↔ j ∈ S) := fun h => hj' (h.1 hi)
    simp [hKdef, blockDiag, this]
  rw [← hKcross]
  have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖((blockDiag M S + (t : ℂ) • K)⁻¹ * K).trace‖ ≤
      2 * Real.sqrt (min (S.card : ℝ) Sᶜ.card) *
        Real.sqrt (∑ i ∈ S, ∑ j ∈ Sᶜ, ‖K i j‖ ^ 2) / c := by
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hseg := imNeg_segment hd hM ht.1.le ht.2
    refine norm_trace_inv_mul_le hc hseg ?_ S hK hKs
    rw [Matrix.transpose_add, Matrix.transpose_smul, hKs, transpose_blockDiag hMs]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  simpa using h

end Blocks

/-! ### Interlacing on the boundary -/

section Interlacing

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem posIdx_le_card {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℝ}
    (hA : A.IsHermitian) : posIdx A ≤ Fintype.card m := by
  rw [posIdx_eq_eigCount hA]
  have h := eigCount_Ioi_add_eigCount_Iic hA
  exact_mod_cast (by omega : LTFixedRank.eigCount hA (Set.Ioi 0) ≤ Fintype.card m)

/-- By interlacing, `|n₊(X) − n₊(X_S) − n₊(X_{Sᶜ})| ≤ min(|S|, |Sᶜ|)`. -/
theorem abs_posIdx_sub_subIdx_le {X : Matrix ι ι ℝ} (hX : X.IsHermitian) (S : Finset ι) :
    |posIdx X - subIdx X S - subIdx X Sᶜ| ≤ min (S.card : ℝ) Sᶜ.card := by
  have hb := posIdx_submatrix_le hX (Subtype.val_injective (p := (· ∈ S)))
  have hc := posIdx_submatrix_le hX (Subtype.val_injective (p := (· ∈ Sᶜ)))
  have hb' := posIdx_le_submatrix_add hX (Subtype.val_injective (p := (· ∈ S)))
  have hc' := posIdx_le_submatrix_add hX (Subtype.val_injective (p := (· ∈ Sᶜ)))
  have hb1 := posIdx_le_card (hX.submatrix (Subtype.val : S → ι))
  have hc1 := posIdx_le_card (hX.submatrix (Subtype.val : ↥Sᶜ → ι))
  have hb0 : 0 ≤ subIdx X S := Nat.cast_nonneg _
  have hc0 : 0 ≤ subIdx X Sᶜ := Nat.cast_nonneg _
  have hS : S.card + Sᶜ.card = Fintype.card ι := Finset.card_add_card_compl S
  have e1 : ((Fintype.card ι - Fintype.card S : ℕ) : ℝ) = Sᶜ.card := by
    rw [Fintype.card_coe, ← hS, Nat.add_sub_cancel_left]
  have e2 : ((Fintype.card ι - Fintype.card ↥Sᶜ : ℕ) : ℝ) = S.card := by
    rw [Fintype.card_coe, ← hS, Nat.add_sub_cancel]
  rw [Fintype.card_coe] at hb1 hc1
  rw [e1] at hb'
  rw [e2] at hc'
  unfold subIdx at hb0 hc0 ⊢
  rw [abs_le]
  rcases min_cases (S.card : ℝ) Sᶜ.card with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
    constructor <;> linarith

end Interlacing

/-! ### Boundary values and invertibility on the real axis -/

section Boundary

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Boundary values of the imaginary part of the trace-log difference of a split: if
`F(t + iy) → Y` as `y ↓ 0`, with `Im F ≤ 0` and `Y` real symmetric with invertible diagonal blocks,
then `Im f(t + iy) → π (n₊(Y) − n₊(Y_S) − n₊(Y_{Sᶜ}))`. -/
theorem tendsto_im_logDet_split {F : ℂ → Matrix ι ι ℂ} {Y : Matrix ι ι ℝ} (hY : Y.IsSymm)
    (S : Finset ι) (t : ℝ)
    (hF : Tendsto (fun y : ℝ => F ((t : ℂ) + (y : ℂ) * Complex.I)) (𝓝[>] 0)
      (𝓝 (Y.map Complex.ofReal)))
    (hneg : ∀ᶠ y : ℝ in 𝓝[>] 0, ImNeg 0 (F ((t : ℂ) + (y : ℂ) * Complex.I)))
    (hdet : Y.det ≠ 0) (hdetS : (Y.submatrix (Subtype.val : S → ι) Subtype.val).det ≠ 0)
    (hdetSc : (Y.submatrix (Subtype.val : ↥Sᶜ → ι) Subtype.val).det ≠ 0) :
    Tendsto (fun y : ℝ =>
        (logDet (F ((t : ℂ) + (y : ℂ) * Complex.I)) -
          logDet ((F ((t : ℂ) + (y : ℂ) * Complex.I)).submatrix (Subtype.val : S → ι)
            Subtype.val) -
          logDet ((F ((t : ℂ) + (y : ℂ) * Complex.I)).submatrix (Subtype.val : ↥Sᶜ → ι)
            Subtype.val)).im) (𝓝[>] 0)
      (𝓝 (π * (posIdx Y - subIdx Y S - subIdx Y Sᶜ))) := by
  have hsub : ∀ (T : Finset ι), Tendsto
      (fun y : ℝ => (F ((t : ℂ) + (y : ℂ) * Complex.I)).submatrix (Subtype.val : T → ι)
        (Subtype.val : T → ι)) (𝓝[>] 0)
      (𝓝 ((Y.submatrix (Subtype.val : T → ι) (Subtype.val : T → ι)).map Complex.ofReal)) := by
    intro T
    rw [← Matrix.submatrix_map]
    exact ((continuous_id.matrix_submatrix _ _).tendsto _).comp hF
  have h1 := tendsto_im_logDet hY hdet hF hneg
  have h2 := tendsto_im_logDet (hY.submatrix _) hdetS (hsub S)
    (hneg.mono fun y h => h.submatrix Subtype.val_injective)
  have h3 := tendsto_im_logDet (hY.submatrix _) hdetSc (hsub Sᶜ)
    (hneg.mono fun y h => h.submatrix Subtype.val_injective)
  have hS : (S.card : ℝ) + Sᶜ.card = Fintype.card ι := by
    exact_mod_cast Finset.card_add_card_compl S
  have hlim : π * (posIdx Y - Fintype.card ι) - π * (subIdx Y S - Fintype.card S) -
      π * (subIdx Y Sᶜ - Fintype.card ↥Sᶜ) = π * (posIdx Y - subIdx Y S - subIdx Y Sᶜ) := by
    rw [Fintype.card_coe, Fintype.card_coe, ← hS]
    ring
  rw [← hlim]
  simp only [Complex.sub_im]
  exact (h1.sub h2).sub h3

/-- A holomorphic family of matrices on the strip `|Im z| < c₀`, invertible at one point and
real on the real axis, is invertible at almost every real point. -/
theorem ae_det_ne_zero {F : ℂ → Matrix ι ι ℂ} {Y : ℝ → Matrix ι ι ℝ} {c₀ : ℝ}
    (hF : ∀ i j, DifferentiableOn ℂ (fun z => F z i j) {z : ℂ | |z.im| < c₀})
    {z₀ : ℂ} (hz₀ : |z₀.im| < c₀) (hdet : (F z₀).det ≠ 0)
    (hFY : ∀ t : ℝ, F t = (Y t).map Complex.ofReal) :
    ∀ᵐ t : ℝ, (Y t).det ≠ 0 := by
  have hU : IsOpen {z : ℂ | |z.im| < c₀} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hconv : Convex ℝ {z : ℂ | |z.im| < c₀} := by
    have h : {z : ℂ | |z.im| < c₀} = Complex.imLm ⁻¹' Ioo (-c₀) c₀ := by
      ext z
      simp [abs_lt]
    rw [h]
    exact (convex_Ioo _ _).linear_preimage Complex.imLm
  have h0 := volume_det_eq_zero hU hconv.isPreconnected hF hz₀ hdet
  rw [ae_iff]
  refine measure_mono_null (fun t ht => ?_) h0
  have ht' : (Y t).det = 0 := not_not.1 ht
  refine ⟨?_, ?_⟩
  · show |(t : ℂ).im| < c₀
    rw [Complex.ofReal_im, abs_zero]
    exact (abs_nonneg _).trans_lt hz₀
  · rw [hFY t]
    have h := (Complex.ofRealHom.map_det (Y t)).symm
    rw [RingHom.mapMatrix_apply] at h
    rw [show (Y t).map Complex.ofReal = (Y t).map Complex.ofRealHom from rfl, h, ht',
      map_zero]

end Boundary

/-! ### The point matrix on the sector -/

section Sector

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- On `0 ≤ Im z < π/4`, `Re z ≤ 1`: `Im (M(e^z) − P) ≤ −c (4/π) e^{2 Re z} Im z` for real
symmetric `P`, where `c` is a constant in the lower bound of (field) for the points `x`. -/
theorem imNeg_markMatC_sub {x : ι → Plane} {cf : ℝ} (hcf : 0 < cf)
    (hfield : ∀ k : ℂ, |k.im| < k.re → ‖k‖ ≤ 4 → 0 ≤ (k ^ 2).im → ∀ M : Matrix ι ι ℂ,
      (∀ i j, i ≠ j → M i j = besselK0C (k * ‖x i - x j‖)) →
      (∀ i, (M i i).im = -Complex.arg k) → ∀ a : ι → ℂ,
        cf * (k ^ 2).im * ∑ i, ‖a i‖ ^ 2 ≤
          -(∑ i, ∑ j, conj (a i) * a j * ((M i j).im : ℂ)).re)
    (s : ι → ℝ) {P : Matrix ι ι ℝ} (hP : P.IsSymm) {z : ℂ} (h0 : 0 ≤ z.im) (h1 : z.im < π / 4)
    (hre : z.re ≤ 1) :
    ImNeg (cf * (4 / π * Real.exp (2 * z.re) * z.im)) (markMatC s x z - P.map Complex.ofReal) := by
  have hk1 := abs_exp_im_lt_re h0 h1
  have hk2 := norm_exp_le_four hre
  have hge := exp_sq_im_ge h0 h1.le
  have hk3 : 0 ≤ ((Complex.exp z) ^ 2).im :=
    le_trans (by have := Real.exp_pos (2 * z.re); positivity) hge
  have hdiag : ∀ i, (markMatC s x z i i).im = -Complex.arg (Complex.exp z) := by
    intro i
    rw [markMatC_diag, arg_exp_eq (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    simp
  have hform := hfield (Complex.exp z) hk1 hk2 hk3 (markMatC s x z)
    (fun i j hij => markMatC_off s x z hij) hdiag
  have hsymm :
      (markMatC s x z - P.map Complex.ofReal)ᵀ = markMatC s x z - P.map Complex.ofReal := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.map_apply]
    rw [markMatC_symm, hP.apply]
  refine ImNeg.mono (imNeg_of_im_form hsymm fun a => ?_)
    (mul_le_mul_of_nonneg_left hge hcf.le)
  simp only [Matrix.sub_apply, Matrix.map_apply, Complex.sub_im, Complex.ofReal_im, sub_zero]
  exact hform a

end Sector

/-! ### The split of the point matrix -/

section Split

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `X(z) = M(e^z) − P`. -/
def ptMat (s : ι → ℝ) (x : ι → Plane) (P : Matrix ι ι ℝ) (z : ℂ) : Matrix ι ι ℂ :=
  markMatC s x z - P.map Complex.ofReal

/-- `f(z) = tr log X(z) − tr log X(z)_S − tr log X(z)_{Sᶜ}`. -/
def splitLog (s : ι → ℝ) (x : ι → Plane) (P : Matrix ι ι ℝ) (S : Finset ι) (z : ℂ) : ℂ :=
  logDet (ptMat s x P z) -
    logDet ((ptMat s x P z).submatrix (Subtype.val : S → ι) Subtype.val) -
    logDet ((ptMat s x P z).submatrix (Subtype.val : ↥Sᶜ → ι) Subtype.val)

/-- `n₊(X) − n₊(X_S) − n₊(X_{Sᶜ})` for `X = M(k) − P`. -/
def splitIdx (s : ι → ℝ) (x : ι → Plane) (P : Matrix ι ι ℝ) (S : Finset ι) (k : ℝ) : ℝ :=
  posIdx (markMat s x k - P) - subIdx (markMat s x k - P) S - subIdx (markMat s x k - P) Sᶜ

omit [Fintype ι] in
theorem ptMat_ofReal (s : ι → ℝ) (x : ι → Plane) (P : Matrix ι ι ℝ) (t : ℝ) :
    ptMat s x P t = (markMat s x (Real.exp t) - P).map Complex.ofReal := by
  ext i j
  simp [ptMat, markMatC_ofReal]

omit [Fintype ι] in
theorem transpose_ptMat (s : ι → ℝ) (x : ι → Plane) {P : Matrix ι ι ℝ} (hP : P.IsSymm)
    (z : ℂ) : (ptMat s x P z)ᵀ = ptMat s x P z := by
  ext i j
  simp only [ptMat, Matrix.transpose_apply, Matrix.sub_apply, Matrix.map_apply]
  rw [markMatC_symm, hP.apply]

omit [Fintype ι] in
theorem differentiableAt_ptMat (s : ι → ℝ) (x : ι → Plane) (P : Matrix ι ι ℝ) {z : ℂ}
    (hz : |z.im| < π / 2) (i j : ι) : DifferentiableAt ℂ (fun w => ptMat s x P w i j) z :=
  (differentiableAt_markMatC s x hz i j).sub_const _

omit [Fintype ι] in
theorem markMat_sub_isHermitian (s : ι → ℝ) (x : ι → Plane) {P : Matrix ι ι ℝ} (hP : P.IsSymm)
    (k : ℝ) : (markMat s x k - P).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.sub_apply, markMat,
    Trace.markMatrix, Trace.yukawaMatrix, Matrix.of_apply]
  rw [hP.apply i j]
  by_cases h : i = j
  · subst h; rfl
  · simp only [h, Ne.symm h, ite_false, norm_sub_rev]

omit [Fintype ι] in
theorem markMat_sub_isSymm (s : ι → ℝ) (x : ι → Plane) {P : Matrix ι ι ℝ} (hP : P.IsSymm)
    (k : ℝ) : (markMat s x k - P).IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  have h := (markMat_sub_isHermitian s x hP k).apply i j
  rwa [star_trivial] at h

theorem splitLog_eq {s : ι → ℝ} {x : ι → Plane} {P : Matrix ι ι ℝ} {S : Finset ι} {z : ℂ}
    {c : ℝ} (hc : 0 < c) (h : ImNeg c (ptMat s x P z)) :
    splitLog s x P S z = logDet (ptMat s x P z) - logDet (blockDiag (ptMat s x P z) S) := by
  rw [logDet_blockDiag hc h S, splitLog]
  ring

theorem differentiableAt_splitLog {s : ι → ℝ} {x : ι → Plane} {P : Matrix ι ι ℝ} {S : Finset ι}
    {z : ℂ} {c : ℝ} (hc : 0 < c) (h : ImNeg c (ptMat s x P z)) (hz : |z.im| < π / 2) :
    DifferentiableAt ℂ (splitLog s x P S) z := by
  have he := differentiableAt_ptMat s x P hz
  have h1 := differentiableAt_logDet_comp (F := ptMat s x P) hc he h
  have h2 := differentiableAt_logDet_comp
    (F := fun w => (ptMat s x P w).submatrix (Subtype.val : S → ι) Subtype.val) hc
    (fun i j => he i j) (h.submatrix Subtype.val_injective)
  have h3 := differentiableAt_logDet_comp
    (F := fun w => (ptMat s x P w).submatrix (Subtype.val : ↥Sᶜ → ι) Subtype.val) hc
    (fun i j => he i j) (h.submatrix Subtype.val_injective)
  exact (h1.sub h2).sub h3

theorem abs_im_splitLog_le {s : ι → ℝ} {x : ι → Plane} {P : Matrix ι ι ℝ} {S : Finset ι}
    {z : ℂ} {c : ℝ} (hc : 0 < c) (h : ImNeg c (ptMat s x P z)) :
    |(splitLog s x P S z).im| ≤ π * Fintype.card ι := by
  rw [splitLog_eq hc h]
  exact abs_im_logDet_sub_le hc (ImNeg.blockDiag h S) h

/-- The cross block of `X(z)`: `|K₀(e^z D)| ≤ K₀((Re e^z) D) ≤ K₀(aD/2)` for `log a ≤ Re z` and
`0 ≤ Im z ≤ π/3`. -/
theorem cross_ptMat_le {x : ι → Plane} (hx : ∀ i j, i ≠ j → 0 < ‖x i - x j‖) (s : ι → ℝ)
    {P : Matrix ι ι ℝ} {S : Finset ι} (hPS : ∀ i j, P i j ≠ 0 → i ∈ S ∧ j ∈ S) {a : ℝ}
    (ha : 0 < a) {z : ℂ} (h0 : 0 ≤ z.im) (h1 : z.im ≤ π / 3) (h2 : Real.log a ≤ z.re) :
    ∑ i ∈ S, ∑ j ∈ Sᶜ, ‖ptMat s x P z i j‖ ^ 2 ≤
      ∑ i ∈ S, ∑ j ∈ Sᶜ, besselK0 (a / 2 * ‖x i - x j‖) ^ 2 := by
  have hre : a / 2 ≤ (Complex.exp z).re := by
    rw [Complex.exp_re]
    have h3 : a ≤ Real.exp z.re := by
      calc a = Real.exp (Real.log a) := (Real.exp_log ha).symm
        _ ≤ Real.exp z.re := Real.exp_le_exp.2 h2
    have h4 : 1 / 2 ≤ Real.cos z.im := by
      rw [← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]) h1
    nlinarith [Real.exp_pos z.re]
  refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
  have hj' : j ∉ S := Finset.mem_compl.1 hj
  have hij : i ≠ j := fun h => hj' (h ▸ hi)
  have hP0 : P i j = 0 := by
    by_contra h
    exact hj' (hPS i j h).2
  have hXij : ptMat s x P z i j = besselK0C (Complex.exp z * ‖x i - x j‖) := by
    simp only [ptMat, Matrix.sub_apply, Matrix.map_apply, hP0, Complex.ofReal_zero, sub_zero]
    exact markMatC_off s x z hij
  have hD := hx i j hij
  rw [hXij]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  refine (LTFixedRank.norm_besselK0C_exp_mul_le z _).trans ?_
  exact LTFixedRank.besselK0_antitoneOn (Set.mem_Ioi.2 (by positivity))
    (Set.mem_Ioi.2 (mul_pos (by linarith) hD)) (mul_le_mul_of_nonneg_right hre hD.le)

/-- The size of `f` on the rectangle: `|f(z)| ≤ 2 √q ε' / (c (4/π) a² Im z)`. -/
theorem norm_splitLog_le {x : ι → Plane} (hx : ∀ i j, i ≠ j → 0 < ‖x i - x j‖) (s : ι → ℝ)
    {P : Matrix ι ι ℝ} (hP : P.IsSymm) {S : Finset ι} (hPS : ∀ i j, P i j ≠ 0 → i ∈ S ∧ j ∈ S)
    {a ε' cf : ℝ} {q : ℕ} (ha : 0 < a) (hε' : 0 < ε') (hcf : 0 < cf)
    (hq : min (S.card : ℝ) Sᶜ.card ≤ q)
    (hcross : ∑ i ∈ S, ∑ j ∈ Sᶜ, besselK0 (a / 2 * ‖x i - x j‖) ^ 2 ≤ ε' ^ 2) {z : ℂ}
    (h0 : 0 < z.im) (h1 : z.im ≤ π / 3) (h2 : Real.log a ≤ z.re)
    (hneg : ImNeg (cf * (4 / π * Real.exp (2 * z.re) * z.im)) (ptMat s x P z)) :
    ‖splitLog s x P S z‖ ≤ π * Real.sqrt q * ε' / (2 * cf * a ^ 2) / z.im := by
  have hc : 0 < cf * (4 / π * Real.exp (2 * z.re) * z.im) := by positivity
  rw [splitLog_eq hc hneg]
  refine (norm_logDet_sub_blockDiag_le hc hneg (transpose_ptMat s x hP z) S).trans ?_
  have hS1 : Real.sqrt (min (S.card : ℝ) Sᶜ.card) ≤ Real.sqrt q := Real.sqrt_le_sqrt hq
  have hS2 : Real.sqrt (∑ i ∈ S, ∑ j ∈ Sᶜ, ‖ptMat s x P z i j‖ ^ 2) ≤ ε' := by
    calc _ ≤ Real.sqrt (ε' ^ 2) :=
          Real.sqrt_le_sqrt ((cross_ptMat_le hx s hPS ha h0.le h1 h2).trans hcross)
      _ = ε' := Real.sqrt_sq hε'.le
  have hexp : a ^ 2 ≤ Real.exp (2 * z.re) := by
    have h3 : a ≤ Real.exp z.re := by
      calc a = Real.exp (Real.log a) := (Real.exp_log ha).symm
        _ ≤ Real.exp z.re := Real.exp_le_exp.2 h2
    calc a ^ 2 ≤ Real.exp z.re ^ 2 := pow_le_pow_left₀ ha.le h3 2
      _ = Real.exp (2 * z.re) := by rw [← Real.exp_nat_mul]; ring_nf
  have hden : cf * (4 / π * a ^ 2 * z.im) ≤ cf * (4 / π * Real.exp (2 * z.re) * z.im) := by
    gcongr
  have hden0 : 0 < cf * (4 / π * a ^ 2 * z.im) := by positivity
  calc 2 * Real.sqrt (min (S.card : ℝ) Sᶜ.card) *
        Real.sqrt (∑ i ∈ S, ∑ j ∈ Sᶜ, ‖ptMat s x P z i j‖ ^ 2) /
          (cf * (4 / π * Real.exp (2 * z.re) * z.im))
      ≤ 2 * Real.sqrt q * ε' / (cf * (4 / π * a ^ 2 * z.im)) := by
        gcongr
    _ = π * Real.sqrt q * ε' / (2 * cf * a ^ 2) / z.im := by
        have hπ : π ≠ 0 := Real.pi_ne_zero
        field_simp
        ring

/-- `|n₊(X) − n₊(X_S) − n₊(X_{Sᶜ})| ≤ min(|S|, |Sᶜ|)` for `X = M(k) − P`. -/
theorem abs_splitIdx_le (s : ι → ℝ) (x : ι → Plane) {P : Matrix ι ι ℝ} (hP : P.IsSymm)
    (S : Finset ι) (k : ℝ) : |splitIdx s x P S k| ≤ min (S.card : ℝ) Sᶜ.card :=
  abs_posIdx_sub_subIdx_le (markMat_sub_isHermitian s x hP k) S

/-- Boundary values of `Im f` at almost every real point. -/
theorem ae_tendsto_im_splitLog (s : ι → ℝ) (x : ι → Plane) {P : Matrix ι ι ℝ} (hP : P.IsSymm)
    (S : Finset ι) {c₀ : ℝ} (hc₀ : c₀ ≤ π / 2)
    (hneg : ∀ z : ℂ, 0 < z.im → z.im < c₀ → z.re ≤ 1 → ImNeg 0 (ptMat s x P z))
    {z₀ : ℂ} (hz₀ : |z₀.im| < c₀) {c : ℝ} (hc : 0 < c) (hz₀neg : ImNeg c (ptMat s x P z₀)) :
    ∀ᵐ t : ℝ, t ≤ 1 → Tendsto (fun y : ℝ => (splitLog s x P S ((t : ℂ) + (y : ℂ) * Complex.I)).im)
      (𝓝[>] 0) (𝓝 (π * splitIdx s x P S (Real.exp t))) := by
  have hc₀0 : 0 < c₀ := (abs_nonneg _).trans_lt hz₀
  have hstrip : ∀ i j, DifferentiableOn ℂ (fun z => ptMat s x P z i j) {z : ℂ | |z.im| < c₀} :=
    fun i j z hz => (differentiableAt_ptMat s x P
      (lt_of_lt_of_le (show |z.im| < c₀ from hz) hc₀) i j).differentiableWithinAt
  have hY : ∀ t : ℝ, ptMat s x P t = (markMat s x (Real.exp t) - P).map Complex.ofReal :=
    ptMat_ofReal s x P
  have hae : ∀ᵐ t : ℝ, (markMat s x (Real.exp t) - P).det ≠ 0 :=
    ae_det_ne_zero hstrip hz₀ (hz₀neg.det_ne_zero hc) hY
  have haeS : ∀ T : Finset ι, ∀ᵐ t : ℝ,
      ((markMat s x (Real.exp t) - P).submatrix (Subtype.val : T → ι)
        (Subtype.val : T → ι)).det ≠ 0 := by
    intro T
    exact ae_det_ne_zero
      (F := fun z => (ptMat s x P z).submatrix (Subtype.val : T → ι) (Subtype.val : T → ι))
      (fun i j => hstrip i j) hz₀ ((hz₀neg.submatrix Subtype.val_injective).det_ne_zero hc)
      (fun t => by simp only [hY t, Matrix.submatrix_map])
  filter_upwards [hae, haeS S, haeS Sᶜ] with t hd hdS hdSc ht1
  have hpath : Tendsto (fun y : ℝ => (t : ℂ) + (y : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 (t : ℂ)) := by
    have h : Tendsto (fun y : ℝ => (t : ℂ) + (y : ℂ) * Complex.I) (𝓝 0)
        (𝓝 ((t : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) :=
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).tendsto 0
    rw [Complex.ofReal_zero, zero_mul, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hcont : ContinuousAt (ptMat s x P) (t : ℂ) := by
    have h := differentiableAt_ptMat s x P (z := (t : ℂ))
      (by rw [Complex.ofReal_im, abs_zero]; positivity)
    exact continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => (h i j).continuousAt
  have hF : Tendsto (fun y : ℝ => ptMat s x P ((t : ℂ) + (y : ℂ) * Complex.I)) (𝓝[>] 0)
      (𝓝 ((markMat s x (Real.exp t) - P).map Complex.ofReal)) := by
    rw [← hY t]
    exact hcont.tendsto.comp hpath
  have hnegt : ∀ᶠ y : ℝ in 𝓝[>] 0, ImNeg 0 (ptMat s x P ((t : ℂ) + (y : ℂ) * Complex.I)) := by
    filter_upwards [Ioo_mem_nhdsGT hc₀0] with y hy
    exact hneg _ (by simpa using hy.1) (by simpa using hy.2) (by simpa using ht1)
  exact tendsto_im_logDet_split (markMat_sub_isSymm s x hP _) S t hF hnegt hd hdS hdSc

end Split

/-! ### The contour estimate for a split -/

/-- The contour estimate applied to `f`, with `c₀ = π/4`, `δ = min(ε', π/16)`, `m = πq` and
`A = π √q ε' / (2 c a²)`. -/
theorem abs_integral_splitIdx_le : ∀ csep : ℝ, 0 < csep → ∃ cf Cc : ℝ, 0 < cf ∧ 0 < Cc ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (s : ι → ℝ) (x : ι → Plane),
      (∀ i j, i ≠ j → csep ≤ dist (x i) (x j)) →
      ∀ (S : Finset ι) (P : Matrix ι ι ℝ) (ρ a a' ε' : ℝ) (q : ℕ),
        P.IsSymm → (∀ i j, P i j ≠ 0 → i ∈ S ∧ j ∈ S) →
        0 < ρ → 0 < a → a ≤ a' → a' ≤ 1 → 0 < ε' →
        min S.card Sᶜ.card ≤ q →
        ∑ i ∈ S, ∑ j ∈ Sᶜ, besselK0 (a / 2 * dist (x i) (x j)) ^ 2 ≤ ε' ^ 2 →
        |∫ t in Real.log a..Real.log a', Real.exp (ρ * t) * (π * splitIdx s x P S (Real.exp t))| ≤
          Cc * Real.exp (ρ * Real.log a') * (π * q * min ε' (π / 16) +
            π * Real.sqrt q * ε' / (2 * cf * a ^ 2) *
              (1 + (Real.log a' - Real.log a) + |Real.log (min ε' (π / 16))|)) := by
  intro csep hcsep
  obtain ⟨cf, hcf, hfield⟩ := neg_im_form_ge.{0} hcsep
  obtain ⟨Cc, hCc, hcont⟩ := contour_estimate (c₀ := π / 4) (by positivity)
  refine ⟨cf, Cc, hcf, hCc, ?_⟩
  intro ι _ _ s x hx S P ρ a a' ε' q hP hPS hρ ha haa' ha'1 hε' hq hcross
  have hx' : ∀ i j, i ≠ j → csep ≤ ‖x i - x j‖ := fun i j h => by
    rw [← dist_eq_norm]; exact hx i j h
  have hxpos : ∀ i j, i ≠ j → 0 < ‖x i - x j‖ := fun i j h => hcsep.trans_le (hx' i j h)
  have hcross' : ∑ i ∈ S, ∑ j ∈ Sᶜ, besselK0 (a / 2 * ‖x i - x j‖) ^ 2 ≤ ε' ^ 2 := by
    simpa only [dist_eq_norm] using hcross
  have hloga' : Real.log a' ≤ 0 := Real.log_nonpos (ha.trans_le haa').le ha'1
  have hlogle : Real.log a ≤ Real.log a' := Real.log_le_log ha haa'
  have hneg : ∀ z : ℂ, 0 ≤ z.im → z.im < π / 4 → z.re ≤ 1 →
      ImNeg (cf * (4 / π * Real.exp (2 * z.re) * z.im)) (ptMat s x P z) := fun z h0 h1 hre =>
    imNeg_markMatC_sub hcf (hfield x hx') s hP h0 h1 hre
  have hc : ∀ z : ℂ, 0 < z.im → 0 < cf * (4 / π * Real.exp (2 * z.re) * z.im) := fun z hz => by
    positivity
  have hR : ∀ z ∈ Icc (Real.log a) (Real.log a') ×ℂ Ioo 0 (π / 4),
      0 < z.im ∧ z.im < π / 4 ∧ Real.log a ≤ z.re ∧ z.re ≤ 1 := by
    intro z hz
    rw [Complex.mem_reProdIm] at hz
    exact ⟨hz.2.1, hz.2.2, hz.1.1, by linarith [hz.1.2]⟩
  have hqR : min (S.card : ℝ) Sᶜ.card ≤ q := by exact_mod_cast hq
  have hz₀im : (((π / 8 : ℝ) : ℂ) * Complex.I).im = π / 8 := by simp
  have hz₀re : (((π / 8 : ℝ) : ℂ) * Complex.I).re = 0 := by simp
  refine hcont (splitLog s x P S) (fun t => π * splitIdx s x P S (Real.exp t)) (Real.log a)
    (Real.log a') (π * Real.sqrt q * ε' / (2 * cf * a ^ 2)) (π * q) (min ε' (π / 16)) ρ
    (π * Fintype.card ι) hlogle (by positivity) (by positivity) (lt_min hε' (by positivity))
    ((min_le_right _ _).trans (le_of_eq (by ring))) hρ.le ?_ ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨h0, h1, -, h3⟩ := hR z hz
    exact differentiableAt_splitLog (hc z h0) (hneg z h0.le h1 h3)
      (by rw [abs_of_pos h0]; linarith [Real.pi_pos])
  · intro z hz
    obtain ⟨h0, h1, h2, h3⟩ := hR z hz
    exact norm_splitLog_le hxpos s hP hPS ha hε' hcf hqR hcross' h0
      (by linarith [Real.pi_pos]) h2 (hneg z h0.le h1 h3)
  · intro z hz
    obtain ⟨h0, h1, -, h3⟩ := hR z hz
    exact abs_im_splitLog_le (hc z h0) (hneg z h0.le h1 h3)
  · have h := ae_tendsto_im_splitLog s x hP S (c₀ := π / 4) (by linarith [Real.pi_pos])
      (fun z h0 h1 hre => (hneg z h0.le h1 hre).mono (hc z h0).le)
      (z₀ := ((π / 8 : ℝ) : ℂ) * Complex.I)
      (by rw [hz₀im, abs_of_pos (by positivity)]; linarith [Real.pi_pos])
      (hc _ (by rw [hz₀im]; positivity))
      (hneg _ (by rw [hz₀im]; positivity) (by rw [hz₀im]; linarith [Real.pi_pos])
        (by rw [hz₀re]; norm_num))
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae h] with t ht h'
    exact h' (by linarith [ht.2])
  · refine Filter.Eventually.of_forall fun t => ?_
    rw [abs_mul, abs_of_pos Real.pi_pos]
    exact mul_le_mul_of_nonneg_left ((abs_splitIdx_le s x hP S _).trans hqR) Real.pi_pos.le

/-- The arithmetic closing the decoupling estimate. -/
theorem decouple_arith {Cc cf ρ a a' ε' J : ℝ} {q : ℕ} (hCc : 0 < Cc) (hcf : 0 < cf)
    (hρ : 0 < ρ) (ha : 0 < a) (haa' : a ≤ a') (ha'1 : a' ≤ 1) (hε' : 0 < ε')
    (hJ : |J| ≤ Cc * Real.exp (ρ * Real.log a') * (π * q * min ε' (π / 16) +
      π * Real.sqrt q * ε' / (2 * cf * a ^ 2) *
        (1 + (Real.log a' - Real.log a) + |Real.log (min ε' (π / 16))|))) :
    ρ / π * |J| ≤ Cc * (1 + 3 / cf) * ρ * q * ε' * (1 + |Real.log ε'| + |Real.log a|) / a ^ 2 := by
  have hπ : 0 < π := Real.pi_pos
  have ha' : 0 < a' := ha.trans_le haa'
  have hloga : Real.log a ≤ 0 := Real.log_nonpos ha.le (haa'.trans ha'1)
  have hloga' : Real.log a' ≤ 0 := Real.log_nonpos ha'.le ha'1
  set δ := min ε' (π / 16) with hδdef
  have hδ0 : 0 < δ := lt_min hε' (by positivity)
  have he1 : Real.exp (ρ * Real.log a') ≤ 1 :=
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hρ.le hloga')
  have hlogδ : |Real.log δ| ≤ |Real.log ε'| + 5 := by
    rcases le_total ε' (π / 16) with h | h
    · rw [hδdef, min_eq_left h]
      linarith [abs_nonneg (Real.log ε')]
    · rw [hδdef, min_eq_right h]
      have h1 : Real.log (π / 16) ≤ 0 :=
        Real.log_nonpos (by positivity) (by linarith [Real.pi_le_four])
      have h2 : -Real.log (π / 16) ≤ 5 := by
        rw [← Real.log_inv, inv_div]
        have h3 := Real.log_le_sub_one_of_pos (show 0 < 16 / π by positivity)
        have h4 : 16 / π ≤ 16 / 3 := by
          rw [div_le_div_iff₀ hπ (by norm_num)]
          nlinarith [Real.pi_gt_three]
        linarith
      rw [abs_of_nonpos h1]
      linarith [abs_nonneg (Real.log ε')]
  have hsq : Real.sqrt q ≤ q := by
    have h : (q : ℝ) ≤ (q : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero q
    calc Real.sqrt q ≤ Real.sqrt ((q : ℝ) ^ 2) := Real.sqrt_le_sqrt h
      _ = q := Real.sqrt_sq (Nat.cast_nonneg q)
  set L := 1 + |Real.log ε'| + |Real.log a| with hLdef
  have hL1 : 1 ≤ L := by
    rw [hLdef]
    linarith [abs_nonneg (Real.log ε'), abs_nonneg (Real.log a)]
  have ha2 : 0 < a ^ 2 := by positivity
  have ha21 : a ^ 2 ≤ 1 := by
    have : a ≤ 1 := haa'.trans ha'1
    nlinarith
  have hfac : 1 + (Real.log a' - Real.log a) + |Real.log δ| ≤ 6 * L := by
    have h1 : Real.log a' - Real.log a ≤ |Real.log a| := by
      rw [abs_of_nonpos hloga]
      linarith
    rw [hLdef]
    linarith [abs_nonneg (Real.log ε'), abs_nonneg (Real.log a)]
  have hfac0 : 0 ≤ 1 + (Real.log a' - Real.log a) + |Real.log δ| := by
    have h1 : Real.log a ≤ Real.log a' := Real.log_le_log ha haa'
    linarith [abs_nonneg (Real.log δ)]
  have hAle : π * Real.sqrt q * ε' / (2 * cf * a ^ 2) ≤ π * q * ε' / (2 * cf * a ^ 2) := by
    gcongr
  have hA0 : 0 ≤ π * Real.sqrt q * ε' / (2 * cf * a ^ 2) := by positivity
  have hinner : π * q * δ + π * Real.sqrt q * ε' / (2 * cf * a ^ 2) *
      (1 + (Real.log a' - Real.log a) + |Real.log δ|) ≤
      π * q * ε' * L / a ^ 2 * (1 + 3 / cf) := by
    have h1 : π * q * δ ≤ π * q * ε' := by
      have : δ ≤ ε' := min_le_left _ _
      gcongr
    have h2 : π * q * ε' ≤ π * q * ε' * L / a ^ 2 := by
      rw [le_div_iff₀ ha2]
      have : 0 ≤ π * q * ε' := by positivity
      nlinarith
    have h3 : π * Real.sqrt q * ε' / (2 * cf * a ^ 2) *
        (1 + (Real.log a' - Real.log a) + |Real.log δ|) ≤
        π * q * ε' / (2 * cf * a ^ 2) * (6 * L) :=
      mul_le_mul hAle hfac hfac0 (by positivity)
    have h4 : π * q * ε' / (2 * cf * a ^ 2) * (6 * L) = π * q * ε' * L / a ^ 2 * (3 / cf) := by
      field_simp
      ring
    calc π * q * δ + π * Real.sqrt q * ε' / (2 * cf * a ^ 2) *
          (1 + (Real.log a' - Real.log a) + |Real.log δ|)
        ≤ π * q * ε' * L / a ^ 2 + π * q * ε' * L / a ^ 2 * (3 / cf) := by
          rw [← h4]
          linarith
      _ = π * q * ε' * L / a ^ 2 * (1 + 3 / cf) := by ring
  have hinner0 : 0 ≤ π * q * δ + π * Real.sqrt q * ε' / (2 * cf * a ^ 2) *
      (1 + (Real.log a' - Real.log a) + |Real.log δ|) := by
    have : 0 ≤ π * q * δ := by positivity
    have := mul_nonneg hA0 hfac0
    linarith
  have hfinal : |J| ≤ Cc * (π * q * ε' * L / a ^ 2 * (1 + 3 / cf)) := by
    refine hJ.trans ?_
    calc Cc * Real.exp (ρ * Real.log a') * (π * q * δ + π * Real.sqrt q * ε' / (2 * cf * a ^ 2) *
          (1 + (Real.log a' - Real.log a) + |Real.log δ|))
        ≤ Cc * 1 * (π * q * ε' * L / a ^ 2 * (1 + 3 / cf)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left he1 hCc.le) hinner hinner0 (by positivity)
      _ = _ := by ring
  calc ρ / π * |J| ≤ ρ / π * (Cc * (π * q * ε' * L / a ^ 2 * (1 + 3 / cf))) :=
        mul_le_mul_of_nonneg_left hfinal (div_pos hρ hπ).le
    _ = Cc * (1 + 3 / cf) * ρ * q * ε' * L / a ^ 2 := by
        field_simp

end Decouple

end LTSmallExp.Local
