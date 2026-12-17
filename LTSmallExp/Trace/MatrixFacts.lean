import LTSmallExp.Trace.Defs

/-!
# Spectral facts for real symmetric matrices

Blueprint `docs/blueprint/trace.md`, §1. For a real symmetric `A = U diag(λ) Uᵀ` (`U` the
orthogonal matrix of eigenvectors):

* `posProj A = U diag(1_{λ > 0}) Uᵀ` is a symmetric idempotent with `0 ⪯ J ⪯ 1`;
* `posPartM A = A J = U diag(λ₊) Uᵀ` and `negPartM A = A J - A = U diag(λ₋) Uᵀ` are positive
  semidefinite, `J A₊ = A₊`, `J A₋ = 0`;
* `tr(J A) = tr A₊`, `tr J = n₊(A)`, `tr A₊ - tr A₋ = tr A`;
* `trace_mul_le_posTrace`: `tr(QY) ≤ tr Y₊` for `0 ⪯ Q ⪯ 1` (variational formula), with the
  consequences `Σ_{i ∈ S} Y_ii ≤ tr Y₊` and the Lipschitz bound
  `tr X₊ - tr Y₊ ≤ Σ_{ij} |X_ij - Y_ij|`;
* `posIndex_mono`: `n₊` is monotone for the order of quadratic forms.
-/

open Matrix

noncomputable section

namespace LTSmallExp.Trace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Conjugation by an orthogonal matrix -/

section Conj

variable {U : Matrix ι ι ℝ}

theorem conj_mul_conj (hU : Uᵀ * U = 1) (d e : ι → ℝ) :
    U * diagonal d * Uᵀ * (U * diagonal e * Uᵀ) = U * diagonal (d * e) * Uᵀ := by
  have : U * diagonal d * Uᵀ * (U * diagonal e * Uᵀ) =
      U * diagonal d * (Uᵀ * U) * diagonal e * Uᵀ := by
    simp only [Matrix.mul_assoc]
  rw [this, hU, Matrix.mul_one, Matrix.mul_assoc U, diagonal_mul_diagonal]
  rfl

theorem trace_conj (hU : Uᵀ * U = 1) (d : ι → ℝ) : (U * diagonal d * Uᵀ).trace = ∑ i, d i := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, trace_diagonal]

theorem transpose_conj (d : ι → ℝ) : (U * diagonal d * Uᵀ)ᵀ = U * diagonal d * Uᵀ := by
  rw [transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]

theorem isHermitian_conj (d : ι → ℝ) : (U * diagonal d * Uᵀ).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_conj]

theorem posSemidef_conj {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) : (U * diagonal d * Uᵀ).PosSemidef := by
  simpa [conjTranspose_eq_transpose_of_trivial] using
    (PosSemidef.diagonal (fun i => hd i)).mul_mul_conjTranspose_same U

theorem conj_apply (d : ι → ℝ) (i j : ι) :
    (U * diagonal d * Uᵀ) i j = ∑ k, U i k * d k * U j k := by
  simp [Matrix.mul_apply, diagonal, transpose_apply]

/-- Rows of an orthogonal matrix are unit vectors. -/
theorem sum_sq_row (hU' : U * Uᵀ = 1) (i : ι) : ∑ k, U i k ^ 2 = 1 := by
  have := congrFun (congrFun hU' i) i
  simpa [Matrix.mul_apply, transpose_apply, sq] using this

theorem abs_conj_apply_le (hU' : U * Uᵀ = 1) {d : ι → ℝ} (hd : ∀ k, |d k| ≤ 1) (i j : ι) :
    |(U * diagonal d * Uᵀ) i j| ≤ 1 := by
  rw [conj_apply]
  calc |∑ k, U i k * d k * U j k| ≤ ∑ k, |U i k * d k * U j k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, (U i k ^ 2 + U j k ^ 2) / 2 := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [abs_mul, abs_mul]
        have h1 : |U i k| * |d k| ≤ |U i k| := mul_le_of_le_one_right (abs_nonneg _) (hd k)
        have h2 : |U i k| * |U j k| ≤ (U i k ^ 2 + U j k ^ 2) / 2 := by
          nlinarith [sq_nonneg (|U i k| - |U j k|), sq_abs (U i k), sq_abs (U j k)]
        nlinarith [abs_nonneg (U j k)]
    _ = 1 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, sum_sq_row hU', sum_sq_row hU']; norm_num

/-- `tr(P · U diag(d) Uᵀ) = Σ_i (UᵀPU)_ii d_i`. -/
theorem trace_mul_conj' (P : Matrix ι ι ℝ) (d : ι → ℝ) :
    (P * (U * diagonal d * Uᵀ)).trace = ∑ i, (Uᵀ * P * U) i i * d i := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc]
  simp [trace, mul_diagonal]

end Conj

/-! ### The eigenvector matrix -/

section Spectral

variable {A : Matrix ι ι ℝ}

/-- The orthogonal matrix of eigenvectors of a real symmetric matrix. -/
abbrev eigU (hA : A.IsHermitian) : Matrix ι ι ℝ := (hA.eigenvectorUnitary : Matrix ι ι ℝ)

theorem eigU_transpose_mul (hA : A.IsHermitian) : (eigU hA)ᵀ * eigU hA = 1 := by
  simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self hA.eigenvectorUnitary

theorem eigU_mul_transpose (hA : A.IsHermitian) : eigU hA * (eigU hA)ᵀ = 1 := by
  simpa [star_eq_conjTranspose] using Unitary.coe_mul_star_self hA.eigenvectorUnitary

theorem eq_eigU_conj (hA : A.IsHermitian) : A = eigU hA * diagonal hA.eigenvalues * (eigU hA)ᵀ := by
  conv_lhs => rw [hA.spectral_theorem]
  simp [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]

/-- The indicator `1_{λ_i > 0}` of the positive eigenvalues. -/
def posInd (hA : A.IsHermitian) (i : ι) : ℝ := if 0 < hA.eigenvalues i then 1 else 0

theorem posInd_nonneg (hA : A.IsHermitian) (i : ι) : 0 ≤ posInd hA i := by
  unfold posInd; split_ifs <;> norm_num

theorem posInd_le_one (hA : A.IsHermitian) (i : ι) : posInd hA i ≤ 1 := by
  unfold posInd; split_ifs <;> norm_num

theorem posProj_eq (hA : A.IsHermitian) :
    posProj A = eigU hA * diagonal (posInd hA) * (eigU hA)ᵀ := by
  unfold posProj
  rw [dite_eq_left hA]
  simp only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  exact rfl

theorem posTrace_eq (hA : A.IsHermitian) : posTrace A = ∑ i, max (hA.eigenvalues i) 0 := by
  simp only [posTrace, hA, dite_true]

theorem negTrace_eq (hA : A.IsHermitian) : negTrace A = ∑ i, max (-hA.eigenvalues i) 0 := by
  simp only [negTrace, hA, dite_true]

theorem posTrace_nonneg' (hA : A.IsHermitian) : 0 ≤ posTrace A := by
  rw [posTrace_eq hA]; exact Finset.sum_nonneg fun i _ => le_max_right _ _

theorem negTrace_nonneg' (hA : A.IsHermitian) : 0 ≤ negTrace A := by
  rw [negTrace_eq hA]; exact Finset.sum_nonneg fun i _ => le_max_right _ _

theorem posTrace_sub_negTrace (hA : A.IsHermitian) : posTrace A - negTrace A = A.trace := by
  rw [posTrace_eq hA, negTrace_eq hA, hA.trace_eq_sum_eigenvalues, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [RCLike.ofReal_real_eq_id, id]
  rcases le_total (hA.eigenvalues i) 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]; ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h)]; ring

theorem posProj_isHermitian (hA : A.IsHermitian) : (posProj A).IsHermitian := by
  rw [posProj_eq hA]; exact isHermitian_conj _

theorem posProj_transpose (hA : A.IsHermitian) : (posProj A)ᵀ = posProj A := by
  rw [posProj_eq hA]; exact transpose_conj _

theorem posProj_symm (hA : A.IsHermitian) (i j : ι) : posProj A i j = posProj A j i := by
  conv_lhs => rw [← posProj_transpose hA]
  rfl

theorem posProj_posSemidef (hA : A.IsHermitian) : (posProj A).PosSemidef := by
  rw [posProj_eq hA]; exact posSemidef_conj (posInd_nonneg hA)

theorem one_sub_posProj_eq (hA : A.IsHermitian) :
    1 - posProj A = eigU hA * diagonal (fun i => 1 - posInd hA i) * (eigU hA)ᵀ := by
  rw [posProj_eq hA, ← diagonal_sub, diagonal_one, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, eigU_mul_transpose]

theorem one_sub_posProj_posSemidef (hA : A.IsHermitian) : (1 - posProj A).PosSemidef := by
  rw [one_sub_posProj_eq hA]
  exact posSemidef_conj fun i => sub_nonneg.2 (posInd_le_one hA i)

theorem posProj_mul_self (hA : A.IsHermitian) : posProj A * posProj A = posProj A := by
  have e : posInd hA * posInd hA = posInd hA := by
    funext i; simp only [Pi.mul_apply, posInd]; split_ifs <;> norm_num
  rw [posProj_eq hA, conj_mul_conj (eigU_transpose_mul hA), e]

theorem abs_posProj_le (hA : A.IsHermitian) (i j : ι) : |posProj A i j| ≤ 1 := by
  rw [posProj_eq hA]
  refine abs_conj_apply_le (eigU_mul_transpose hA) (fun k => ?_) i j
  rw [abs_le]; exact ⟨by linarith [posInd_nonneg hA k], posInd_le_one hA k⟩

theorem posProj_diag_nonneg (hA : A.IsHermitian) (i : ι) : 0 ≤ posProj A i i :=
  (posProj_posSemidef hA).diag_nonneg

theorem posProj_diag_le_one (hA : A.IsHermitian) (i : ι) : posProj A i i ≤ 1 := by
  have := (one_sub_posProj_posSemidef hA).diag_nonneg (i := i)
  simpa using this

/-- `A₊ = A J`. -/
def posPartM (A : Matrix ι ι ℝ) : Matrix ι ι ℝ := A * posProj A

/-- `A₋ = A J - A`. -/
def negPartM (A : Matrix ι ι ℝ) : Matrix ι ι ℝ := A * posProj A - A

theorem posPartM_eq (hA : A.IsHermitian) :
    posPartM A = eigU hA * diagonal (fun i => max (hA.eigenvalues i) 0) * (eigU hA)ᵀ := by
  have h : posPartM A = eigU hA * diagonal hA.eigenvalues * (eigU hA)ᵀ *
      (eigU hA * diagonal (posInd hA) * (eigU hA)ᵀ) := by
    rw [posPartM, ← posProj_eq hA, ← eq_eigU_conj hA]
  have e : hA.eigenvalues * posInd hA = fun i => max (hA.eigenvalues i) 0 := by
    funext i
    simp only [Pi.mul_apply, posInd]
    split_ifs with h
    · rw [max_eq_left h.le, mul_one]
    · rw [max_eq_right (not_lt.1 h), mul_zero]
  rw [h, conj_mul_conj (eigU_transpose_mul hA), e]

theorem negPartM_eq (hA : A.IsHermitian) :
    negPartM A = eigU hA * diagonal (fun i => max (-hA.eigenvalues i) 0) * (eigU hA)ᵀ := by
  have h1 : negPartM A = posPartM A - A := rfl
  have h2 : posPartM A - A = eigU hA * diagonal (fun i => max (hA.eigenvalues i) 0) * (eigU hA)ᵀ -
      eigU hA * diagonal hA.eigenvalues * (eigU hA)ᵀ := by
    rw [posPartM_eq hA]; exact congrArg _ (eq_eigU_conj hA)
  rw [h1, h2, ← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
  congr 3
  funext i
  rcases le_total (hA.eigenvalues i) 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]; ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h)]; ring

theorem posPartM_posSemidef (hA : A.IsHermitian) : (posPartM A).PosSemidef := by
  rw [posPartM_eq hA]; exact posSemidef_conj fun i => le_max_right _ _

theorem negPartM_posSemidef (hA : A.IsHermitian) : (negPartM A).PosSemidef := by
  rw [negPartM_eq hA]; exact posSemidef_conj fun i => le_max_right _ _

theorem posPartM_sub_negPartM : posPartM A - negPartM A = A := by
  simp [posPartM, negPartM]

theorem posProj_mul_posPartM (hA : A.IsHermitian) : posProj A * posPartM A = posPartM A := by
  have e : posInd hA * (fun i => max (hA.eigenvalues i) 0) = fun i => max (hA.eigenvalues i) 0 := by
    funext i
    simp only [Pi.mul_apply, posInd]
    split_ifs with h
    · rw [one_mul]
    · rw [zero_mul, max_eq_right (not_lt.1 h)]
  rw [posPartM_eq hA, posProj_eq hA, conj_mul_conj (eigU_transpose_mul hA), e]

theorem posProj_mul_negPartM (hA : A.IsHermitian) : posProj A * negPartM A = 0 := by
  have e : posInd hA * (fun i => max (-hA.eigenvalues i) 0) = 0 := by
    funext i
    simp only [Pi.mul_apply, posInd, Pi.zero_apply]
    split_ifs with h
    · rw [max_eq_right (by linarith), mul_zero]
    · rw [zero_mul]
  rw [negPartM_eq hA, posProj_eq hA, conj_mul_conj (eigU_transpose_mul hA), e]
  simp

theorem trace_posProj_mul (hA : A.IsHermitian) : (posProj A * A).trace = posTrace A := by
  have h : posProj A * A = eigU hA * diagonal (posInd hA) * (eigU hA)ᵀ *
      (eigU hA * diagonal hA.eigenvalues * (eigU hA)ᵀ) := by
    rw [posProj_eq hA]; exact congrArg _ (eq_eigU_conj hA)
  rw [h, conj_mul_conj (eigU_transpose_mul hA), trace_conj (eigU_transpose_mul hA),
    posTrace_eq hA]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.mul_apply, posInd]
  split_ifs with h
  · rw [one_mul, max_eq_left h.le]
  · rw [zero_mul, max_eq_right (not_lt.1 h)]

theorem trace_posProj (hA : A.IsHermitian) : (posProj A).trace =
    ((Finset.univ.filter fun i => 0 < hA.eigenvalues i).card : ℝ) := by
  rw [posProj_eq hA, trace_conj (eigU_transpose_mul hA), Finset.card_filter]
  push_cast
  rfl

end Spectral

/-! ### The variational formula -/

/-- `tr(QY) ≤ tr Y₊` for `0 ⪯ Q ⪯ 1` (blueprint 1.2). -/
theorem trace_mul_le_posTrace {Q Y : Matrix ι ι ℝ} (hY : Y.IsHermitian) (hQ : Q.PosSemidef)
    (hQ1 : (1 - Q).PosSemidef) : (Q * Y).trace ≤ posTrace Y := by
  set U := eigU hY
  have hUU := eigU_transpose_mul hY
  have hUU' := eigU_mul_transpose hY
  have htr : (Q * Y).trace = ∑ i, (Uᵀ * Q * U) i i * hY.eigenvalues i := by
    conv_lhs => rw [eq_eigU_conj hY]
    exact trace_mul_conj' Q _
  have hq0 : ∀ i, 0 ≤ (Uᵀ * Q * U) i i := fun i => by
    have := hQ.conjTranspose_mul_mul_same U
    rw [conjTranspose_eq_transpose_of_trivial] at this
    exact this.diag_nonneg
  have hq1 : ∀ i, (Uᵀ * Q * U) i i ≤ 1 := fun i => by
    have h := hQ1.conjTranspose_mul_mul_same U
    rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      hUU] at h
    have := h.diag_nonneg (i := i)
    simpa using this
  rw [htr, posTrace_eq hY]
  refine Finset.sum_le_sum fun i _ => ?_
  rcases le_total (hY.eigenvalues i) 0 with h | h
  · rw [max_eq_right h]; exact mul_nonpos_of_nonneg_of_nonpos (hq0 i) h
  · rw [max_eq_left h]; exact mul_le_of_le_one_left h (hq1 i)

omit [Fintype ι] in
/-- The coordinate projection onto a set of indices. -/
theorem posSemidef_diagonal_indicator (S : Finset ι) :
    (diagonal fun i => if i ∈ S then (1 : ℝ) else 0).PosSemidef :=
  PosSemidef.diagonal fun i => by dsimp only; split_ifs <;> norm_num

omit [Fintype ι] in
theorem one_sub_diagonal_indicator_posSemidef (S : Finset ι) :
    (1 - diagonal fun i => if i ∈ S then (1 : ℝ) else 0).PosSemidef := by
  rw [← diagonal_one, diagonal_sub]
  exact PosSemidef.diagonal fun i => by dsimp only; split_ifs <;> norm_num

/-- `Σ_{i ∈ S} Y_ii ≤ tr Y₊`. -/
theorem sum_diag_le_posTrace {Y : Matrix ι ι ℝ} (hY : Y.IsHermitian) (S : Finset ι) :
    ∑ i ∈ S, Y i i ≤ posTrace Y := by
  have h := trace_mul_le_posTrace hY (posSemidef_diagonal_indicator S)
    (one_sub_diagonal_indicator_posSemidef S)
  have e : ((diagonal fun i => if i ∈ S then (1 : ℝ) else 0) * Y).trace = ∑ i ∈ S, Y i i := by
    simp [trace, diagonal_mul, Finset.sum_ite_mem]
  linarith

/-- `Σ_i (Y_ii)₊ ≤ tr Y₊`. -/
theorem sum_max_diag_le_posTrace {Y : Matrix ι ι ℝ} (hY : Y.IsHermitian) :
    ∑ i, max (Y i i) 0 ≤ posTrace Y := by
  have h := sum_diag_le_posTrace hY (Finset.univ.filter fun i => 0 < Y i i)
  rw [Finset.sum_filter] at h
  refine le_trans (le_of_eq ?_) h
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · exact max_eq_left hi.le
  · exact max_eq_right (not_lt.1 hi)

/-- The Lipschitz bound `tr X₊ - tr Y₊ ≤ Σ_{ij} |X_ij - Y_ij|` (blueprint 1.2). -/
theorem posTrace_sub_le {X Y : Matrix ι ι ℝ} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    posTrace X - posTrace Y ≤ ∑ i, ∑ j, |X i j - Y i j| := by
  have h1 := trace_posProj_mul hX
  have h2 := trace_mul_le_posTrace hY (posProj_posSemidef hX) (one_sub_posProj_posSemidef hX)
  have h3 : (posProj X * X).trace - (posProj X * Y).trace ≤ ∑ i, ∑ j, |X i j - Y i j| := by
    rw [← trace_sub, ← Matrix.mul_sub]
    simp only [trace, diag, Matrix.mul_apply]
    rw [Finset.sum_comm]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _ |>.trans' (le_abs_self _)) ?_
    refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun j _ => ?_
    rw [abs_mul, Matrix.sub_apply]
    calc |posProj X j i| * |X i j - Y i j| ≤ 1 * |X i j - Y i j| :=
          mul_le_mul_of_nonneg_right (abs_posProj_le hX j i) (abs_nonneg _)
      _ = |X i j - Y i j| := one_mul _
  linarith

theorem abs_posTrace_sub_le {X Y : Matrix ι ι ℝ} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    |posTrace X - posTrace Y| ≤ ∑ i, ∑ j, |X i j - Y i j| := by
  rw [abs_le]
  refine ⟨?_, posTrace_sub_le hX hY⟩
  have := posTrace_sub_le hY hX
  have e : ∑ i, ∑ j, |Y i j - X i j| = ∑ i, ∑ j, |X i j - Y i j| := by
    simp_rw [abs_sub_comm]
  linarith

/-- `tr(PSD · PSD) ≥ 0`. -/
theorem trace_mul_nonneg_of_posSemidef {A B : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  have hAh := hA.isHermitian
  set U := eigU hAh
  have hd : ∀ i, 0 ≤ hAh.eigenvalues i := hA.eigenvalues_nonneg
  have h : (A * B).trace = (B * (U * diagonal hAh.eigenvalues * Uᵀ)).trace := by
    rw [trace_mul_comm]; exact congrArg _ (congrArg _ (eq_eigU_conj hAh))
  rw [h, trace_mul_conj' B _]
  refine Finset.sum_nonneg fun i _ => mul_nonneg ?_ (hd i)
  have := hB.conjTranspose_mul_mul_same U
  rw [conjTranspose_eq_transpose_of_trivial] at this
  exact this.diag_nonneg

/-! ### The positive index -/

theorem posIndex_mono {A B : Matrix ι ι ℝ} (h : ∀ v, v ⬝ᵥ A *ᵥ v ≤ v ⬝ᵥ B *ᵥ v) :
    posIndex A ≤ posIndex B := by
  refine LTFixedRank.formIndex_le fun W hW hAW => LTFixedRank.le_formIndex W fun x hx hx0 => ?_
  have h1 := hAW x hx hx0
  simp only [Set.mem_Ioi, Matrix.toBilin'_apply'] at h1 ⊢
  exact h1.trans_le (h x)

theorem posIndex_eq_card {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    posIndex A = ((Finset.univ.filter fun i => 0 < hA.eigenvalues i).card : ℕ∞) := by
  rw [posIndex, LTFixedRank.formIndex_toBilin' hA, LTFixedRank.eigCount]
  simp [Set.mem_Ioi]

theorem posIndex_toNat_eq_trace {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    ((posIndex A).toNat : ℝ) = (posProj A).trace := by
  rw [posIndex_eq_card hA, trace_posProj hA, ENat.toNat_natCast]

/-! ### Negative semidefinite matrices -/

theorem eigenvalues_nonpos_of_quadForm_nonpos {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (h : ∀ v, v ⬝ᵥ A *ᵥ v ≤ 0) (i : ι) : hA.eigenvalues i ≤ 0 := by
  rw [hA.eigenvalues_eq i]
  simpa using h _

theorem posTrace_eq_zero_of_quadForm_nonpos {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (h : ∀ v, v ⬝ᵥ A *ᵥ v ≤ 0) : posTrace A = 0 := by
  rw [posTrace_eq hA]
  exact Finset.sum_eq_zero fun i _ => max_eq_right (eigenvalues_nonpos_of_quadForm_nonpos hA h i)

theorem posIndex_eq_zero_of_quadForm_nonpos {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (h : ∀ v, v ⬝ᵥ A *ᵥ v ≤ 0) : posIndex A = 0 := by
  rw [posIndex_eq_card hA, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun i _ => not_lt.2 (eigenvalues_nonpos_of_quadForm_nonpos hA h i)

/-! ### Matrices bounded below -/

theorem eigenvalues_ge_of_posSemidef_add {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {m : ℝ}
    (h : (A + m • (1 : Matrix ι ι ℝ)).PosSemidef) (k : ι) : -m ≤ hA.eigenvalues k := by
  have hV := eigU_transpose_mul hA
  have h1 : (eigU hA)ᵀ * A * eigU hA = diagonal hA.eigenvalues := by
    calc (eigU hA)ᵀ * A * eigU hA
        = (eigU hA)ᵀ * (eigU hA * diagonal hA.eigenvalues * (eigU hA)ᵀ) * eigU hA := by
          rw [← eq_eigU_conj hA]
      _ = ((eigU hA)ᵀ * eigU hA) * diagonal hA.eigenvalues * ((eigU hA)ᵀ * eigU hA) := by
          simp only [Matrix.mul_assoc]
      _ = diagonal hA.eigenvalues := by rw [hV, Matrix.one_mul, Matrix.mul_one]
  have e : (eigU hA)ᵀ * (A + m • (1 : Matrix ι ι ℝ)) * eigU hA =
      diagonal hA.eigenvalues + m • (1 : Matrix ι ι ℝ) := by
    rw [Matrix.mul_add, Matrix.add_mul, h1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hV]
  have h2 := (h.conjTranspose_mul_mul_same (eigU hA)).diag_nonneg (i := k)
  rw [conjTranspose_eq_transpose_of_trivial, e] at h2
  simp only [Matrix.add_apply, diagonal_apply_eq, Matrix.smul_apply, one_apply_eq,
    smul_eq_mul, mul_one] at h2
  linarith

/-- If `A ⪰ -m`, then `(A₋)_ii ≤ m (1 - J_ii)`. -/
theorem negPartM_diag_le {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {m : ℝ}
    (h : (A + m • (1 : Matrix ι ι ℝ)).PosSemidef) (i : ι) :
    negPartM A i i ≤ m * (1 - posProj A i i) := by
  have e : m • (1 - posProj A) - negPartM A = eigU hA *
      diagonal (fun k => m * (1 - posInd hA k) - max (-hA.eigenvalues k) 0) * (eigU hA)ᵀ := by
    ext a b
    rw [Matrix.sub_apply, Matrix.smul_apply, one_sub_posProj_eq hA, negPartM_eq hA, conj_apply,
      conj_apply, conj_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hpsd : (m • (1 - posProj A) - negPartM A).PosSemidef := by
    rw [e]
    refine posSemidef_conj fun k => ?_
    have hk := eigenvalues_ge_of_posSemidef_add hA h k
    unfold posInd
    split_ifs with hpos
    · rw [max_eq_right (by linarith)]; ring_nf; exact le_refl _
    · rw [max_eq_left (by linarith)]; linarith
  have h2 := hpsd.diag_nonneg (i := i)
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, one_apply_eq] at h2
  linarith

end LTSmallExp.Trace
