import Mathlib

/-!
# Ky Fan partial sums of eigenvalues

For a real symmetric matrix `A` indexed by a finite type `ι`:

* `eigDesc A k` is the `k`-th largest eigenvalue, **0-indexed** (`eigDesc A 0` is the largest),
  counted with multiplicity, and `0` for `k ≥ card ι`;
* `kyFan A j = ∑_{k < j} eigDesc A k` is the sum of the `j` largest eigenvalues (the paper's
  `T_j(A)`), so `kyFan A (j + 1) - kyFan A j = eigDesc A j` is the paper's `λ_{j+1}(A)`.

Both are junk (`0`) when `A` is not symmetric.
-/

open Matrix

noncomputable section

namespace LTFixedRank

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `k`-th largest eigenvalue (0-indexed, with multiplicity) of a real symmetric matrix;
`0` if `k ≥ card ι` or if `A` is not symmetric. -/
def eigDesc (A : Matrix ι ι ℝ) (k : ℕ) : ℝ :=
  if hA : A.IsHermitian then
    if hk : k < Fintype.card ι then hA.eigenvalues₀ ⟨k, hk⟩ else 0
  else 0

/-- The Ky Fan partial sum `T_j(A)`: the sum of the `j` largest eigenvalues of `A`. -/
def kyFan (A : Matrix ι ι ℝ) (j : ℕ) : ℝ := ∑ k ∈ Finset.range j, eigDesc A k

/-- The Ky Fan constraint set `{P : 0 ≤ P ≤ 1, tr P = j}`. -/
def kyFanSet (ι : Type*) [Fintype ι] [DecidableEq ι] (j : ℕ) : Set (Matrix ι ι ℝ) :=
  {P | P.PosSemidef ∧ (1 - P).PosSemidef ∧ P.trace = j}

@[simp] lemma kyFan_zero (A : Matrix ι ι ℝ) : kyFan A 0 = 0 := by simp [kyFan]

lemma kyFan_succ (A : Matrix ι ι ℝ) (j : ℕ) : kyFan A (j + 1) = kyFan A j + eigDesc A j := by
  simp [kyFan, Finset.sum_range_succ]

lemma eigDesc_of_le {A : Matrix ι ι ℝ} {k : ℕ} (hk : Fintype.card ι ≤ k) : eigDesc A k = 0 := by
  unfold eigDesc; split_ifs <;> first | rfl | omega

lemma eigDesc_eq {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {k : ℕ} (hk : k < Fintype.card ι) :
    eigDesc A k = hA.eigenvalues₀ ⟨k, hk⟩ := by
  rw [eigDesc, dite_eq_left hA, dite_eq_left hk]

lemma kyFan_of_le {A : Matrix ι ι ℝ} {j : ℕ} (hj : Fintype.card ι ≤ j) :
    kyFan A j = kyFan A (Fintype.card ι) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  induction d with
  | zero => rfl
  | succ d ih => rw [← add_assoc, kyFan_succ, eigDesc_of_le (by omega), add_zero, ih (by omega)]

lemma eigDesc_antitone {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {k l : ℕ} (hkl : k ≤ l)
    (hl : l < Fintype.card ι) : eigDesc A l ≤ eigDesc A k := by
  rw [eigDesc_eq hA hl, eigDesc_eq hA (by omega)]
  exact hA.eigenvalues₀_antitone (Fin.mk_le_mk.2 hkl)

/-! ### Variational characterization -/

namespace KyFan

/-- Real orthogonal diagonalization. -/
lemma exists_diag {A : Matrix ι ι ℝ} (hA : A.IsHermitian) : ∃ U : Matrix ι ι ℝ,
    Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ A = U * diagonal hA.eigenvalues * Uᵀ := by
  refine ⟨(hA.eigenvectorUnitary : Matrix ι ι ℝ), ?_, ?_, ?_⟩
  · simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self hA.eigenvectorUnitary
  · simpa [star_eq_conjTranspose] using Unitary.coe_mul_star_self hA.eigenvectorUnitary
  · conv_lhs => rw [hA.spectral_theorem]
    simp [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]

/-- The rank (position in the decreasing order) of the eigenvalue `hA.eigenvalues i`. -/
def rank (ι : Type*) [Fintype ι] (i : ι) : ℕ :=
  ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).symm i : ℕ)

omit [DecidableEq ι] in
lemma rank_lt (i : ι) : rank ι i < Fintype.card ι := Fin.isLt _

lemma eigenvalues_eq_eigDesc {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (i : ι) :
    hA.eigenvalues i = eigDesc A (rank ι i) := by
  rw [eigDesc_eq hA (rank_lt i)]; rfl

omit [DecidableEq ι] in
lemma card_rank_lt {j : ℕ} (hj : j ≤ Fintype.card ι) :
    (Finset.univ.filter fun i : ι => rank ι i < j).card = j := by
  set e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  rw [Finset.card_filter, ← e.sum_comp, ← Finset.card_filter]
  have : (Finset.univ.filter fun k => rank ι (e k) < j) =
      Finset.univ.filter fun k : Fin (Fintype.card ι) => (k : ℕ) < j := by
    congr 1; ext k; simp [rank, e]
  rw [this, Fin.card_filter_val_lt, min_eq_right hj]

lemma kyFan_eq_sum_rank {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (j : ℕ) :
    kyFan A j = ∑ i, if rank ι i < j then hA.eigenvalues i else 0 := by
  set n := Fintype.card ι
  set e := Fintype.equivOfCardEq (Fintype.card_fin n)
  have h1 : kyFan A j = ∑ k ∈ Finset.range n, if k < j then eigDesc A k else 0 := by
    rw [kyFan, ← Finset.sum_filter, ← Finset.sum_filter_of_ne (p := fun k => k < n)]
    · congr 1; ext k; simp; omega
    · intro k _ hk; by_contra h; exact hk (eigDesc_of_le (not_lt.1 h))
  rw [h1, ← Fin.sum_univ_eq_sum_range (fun k => if k < j then eigDesc A k else 0),
    ← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eigenvalues_eq_eigDesc hA]; rfl

lemma trace_mul_conj (P U : Matrix ι ι ℝ) (d : ι → ℝ) :
    (P * (U * diagonal d * Uᵀ)).trace = ∑ i, (Uᵀ * P * U) i i * d i := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc]
  simp [trace, mul_diagonal]

lemma trace_conj_mul_conj {U : Matrix ι ι ℝ} (hUU : Uᵀ * U = 1) (e d : ι → ℝ) :
    (U * diagonal e * Uᵀ * (U * diagonal d * Uᵀ)).trace = ∑ i, e i * d i := by
  have : U * diagonal e * Uᵀ * (U * diagonal d * Uᵀ) = U * (diagonal e * diagonal d) * Uᵀ := by
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᵀ U, hUU, Matrix.one_mul]
  rw [this, trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul, diagonal_mul_diagonal,
    trace_diagonal]

lemma sum_mul_le_of_threshold {α : Type*} (s : Finset α) (d q : α → ℝ) (p : α → Prop)
    [DecidablePred p] (c : ℝ) (h1 : ∀ i, p i → c ≤ d i) (h2 : ∀ i, ¬ p i → d i ≤ c)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) (hsum : ∑ i ∈ s, q i = (s.filter p).card) :
    ∑ i ∈ s, q i * d i ≤ ∑ i ∈ s, if p i then d i else 0 := by
  have key : ∀ i, c * ((if p i then 1 else 0) - q i) ≤ (if p i then d i else 0) - q i * d i := by
    intro i
    by_cases hp : p i
    · simp only [hp, ite_true]; nlinarith [h1 i hp, hq1 i]
    · simp only [hp, ite_false]; nlinarith [h2 i hp, hq0 i]
  have hs := Finset.sum_le_sum fun i (_ : i ∈ s) => key i
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsum,
    Finset.sum_boole] at hs
  simp only [sub_self, mul_zero] at hs
  linarith

end KyFan

open KyFan

lemma trace_le_card_of_mem_kyFanSet {j : ℕ} {P : Matrix ι ι ℝ} (hP : P ∈ kyFanSet ι j) :
    j ≤ Fintype.card ι := by
  have h : (0 : ℝ) ≤ (1 - P).trace := hP.2.1.trace_nonneg
  rw [trace_sub, hP.2.2, trace_one] at h
  exact_mod_cast sub_nonneg.1 h

/-- **Ky Fan, upper bound.** For `0 ≤ P ≤ 1` with `tr P = j`, `tr(P A) ≤ T_j(A)`. -/
theorem trace_mul_le_kyFan {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {j : ℕ} {P : Matrix ι ι ℝ}
    (hP : P ∈ kyFanSet ι j) : (P * A).trace ≤ kyFan A j := by
  have hjn := trace_le_card_of_mem_kyFanSet hP
  obtain ⟨U, hUU, hUU', hAU⟩ := exists_diag hA
  set Q := Uᵀ * P * U
  have hQ : Q.PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hP.1.conjTranspose_mul_mul_same U
  have hQ1 : (1 - Q).PosSemidef := by
    have : 1 - Q = Uᵀ * (1 - P) * U := by
      simp only [Q, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUU]
    rw [this]
    simpa [conjTranspose_eq_transpose_of_trivial] using hP.2.1.conjTranspose_mul_mul_same U
  have htr : (P * A).trace = ∑ i, Q i i * hA.eigenvalues i := by
    exact (congrArg (fun X => (P * X).trace) hAU).trans (trace_mul_conj P U _)
  have hsum : ∑ i, Q i i = ((Finset.univ.filter fun i : ι => rank ι i < j).card : ℝ) := by
    rw [card_rank_lt hjn, ← hP.2.2]
    change Q.trace = P.trace
    simp only [Q]
    rw [trace_mul_comm, ← Matrix.mul_assoc, hUU', Matrix.one_mul]
  rw [htr, kyFan_eq_sum_rank hA]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have hQ0 : ∀ i ∈ Finset.univ, Q i i = 0 := by
      refine (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hQ.diag_nonneg).1 ?_
      rw [hsum]; simp
    simp [hQ0]
  · refine sum_mul_le_of_threshold _ _ _ _ (eigDesc A (j - 1)) (fun i hi => ?_) (fun i hi => ?_)
      (fun i => hQ.diag_nonneg) (fun i => ?_) hsum
    · rw [eigenvalues_eq_eigDesc hA]
      exact eigDesc_antitone hA (by omega) (by omega)
    · rw [eigenvalues_eq_eigDesc hA]
      exact eigDesc_antitone hA (by omega) (rank_lt i)
    · have := hQ1.diag_nonneg (i := i)
      simp at this; linarith

/-- **Ky Fan, attainment.** For `j ≤ card ι` the spectral projection onto the top `j`
eigenvectors lies in `kyFanSet ι j` and attains `T_j(A)`. -/
theorem exists_mem_kyFanSet_trace_mul_eq {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {j : ℕ}
    (hj : j ≤ Fintype.card ι) : ∃ P ∈ kyFanSet ι j, (P * A).trace = kyFan A j := by
  obtain ⟨U, hUU, hUU', hAU⟩ := exists_diag hA
  set E : ι → ℝ := fun i => if rank ι i < j then 1 else 0
  have hE0 : ∀ i, 0 ≤ E i := fun i => by simp only [E]; split_ifs <;> norm_num
  have hE1 : ∀ i, 0 ≤ 1 - E i := fun i => by simp only [E]; split_ifs <;> norm_num
  refine ⟨U * diagonal E * Uᵀ, ⟨?_, ?_, ?_⟩, ?_⟩
  · simpa [conjTranspose_eq_transpose_of_trivial] using
      (PosSemidef.diagonal (fun i => hE0 i)).mul_mul_conjTranspose_same U
  · have : 1 - U * diagonal E * Uᵀ = U * diagonal (fun i => 1 - E i) * Uᵀ := by
      rw [← diagonal_sub, diagonal_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUU']
    rw [this]
    simpa [conjTranspose_eq_transpose_of_trivial] using
      (PosSemidef.diagonal (fun i => hE1 i)).mul_mul_conjTranspose_same U
  · rw [trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul, trace_diagonal]
    simp only [E]
    rw [Finset.sum_boole, card_rank_lt hj]
  · rw [kyFan_eq_sum_rank hA, (congrArg (fun X => (U * diagonal E * Uᵀ * X).trace) hAU).trans
      (trace_conj_mul_conj hUU E _)]
    simp [E]

/-- **Ky Fan's maximum principle**: `T_j(A) = max {tr(P A) : 0 ≤ P ≤ 1, tr P = j}`. -/
theorem isGreatest_kyFan {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {j : ℕ}
    (hj : j ≤ Fintype.card ι) :
    IsGreatest ((fun P => (P * A).trace) '' kyFanSet ι j) (kyFan A j) := by
  obtain ⟨P, hP, hPA⟩ := exists_mem_kyFanSet_trace_mul_eq hA hj
  exact ⟨⟨P, hP, hPA⟩, by rintro _ ⟨Q, hQ, rfl⟩; exact trace_mul_le_kyFan hA hQ⟩

lemma kyFan_card {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    kyFan A (Fintype.card ι) = A.trace := by
  rw [kyFan_eq_sum_rank hA, hA.trace_eq_sum_eigenvalues]
  simp [rank_lt]

/-- `T_j` is subadditive (hence, with `kyFan_smul`, convex) on symmetric matrices. -/
theorem kyFan_add_le {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) (j : ℕ) :
    kyFan (A + B) j ≤ kyFan A j + kyFan B j := by
  rcases le_or_gt j (Fintype.card ι) with hj | hj
  · obtain ⟨P, hP, hPA⟩ := exists_mem_kyFanSet_trace_mul_eq (hA.add hB) hj
    rw [← hPA, Matrix.mul_add, trace_add]
    exact add_le_add (trace_mul_le_kyFan hA hP) (trace_mul_le_kyFan hB hP)
  · rw [kyFan_of_le hj.le, kyFan_of_le (A := A) hj.le, kyFan_of_le (A := B) hj.le,
      kyFan_card (hA.add hB), kyFan_card hA, kyFan_card hB, trace_add]

theorem kyFan_smul {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {t : ℝ} (ht : 0 ≤ t) (j : ℕ) :
    kyFan (t • A) j = t * kyFan A j := by
  have htA : (t • A).IsHermitian := by
    simpa [IsHermitian, conjTranspose_smul] using congrArg (t • ·) hA.eq
  rcases le_or_gt j (Fintype.card ι) with hj | hj
  · apply le_antisymm
    · obtain ⟨P, hP, hPA⟩ := exists_mem_kyFanSet_trace_mul_eq htA hj
      rw [← hPA, Matrix.mul_smul, trace_smul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (trace_mul_le_kyFan hA hP) ht
    · obtain ⟨P, hP, hPA⟩ := exists_mem_kyFanSet_trace_mul_eq hA hj
      rw [← hPA, ← smul_eq_mul, ← trace_smul, ← Matrix.mul_smul]
      exact trace_mul_le_kyFan htA hP
  · rw [kyFan_of_le hj.le, kyFan_of_le (A := A) hj.le, kyFan_card htA, kyFan_card hA,
      trace_smul, smul_eq_mul]

/-! ### Diagonal shifts -/

omit [Fintype ι] in
lemma isHermitian_add_smul_one {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (c : ℝ) :
    (A + c • (1 : Matrix ι ι ℝ)).IsHermitian := by
  ext i k
  have := congrFun (congrFun hA.eq i) k
  by_cases h : i = k
  · subst h; simp
  · simp [h, Ne.symm h] at this ⊢; exact this

theorem kyFan_add_smul_one {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (c : ℝ) {j : ℕ}
    (hj : j ≤ Fintype.card ι) : kyFan (A + c • (1 : Matrix ι ι ℝ)) j = kyFan A j + c * j := by
  have hAc := isHermitian_add_smul_one hA c
  have key : ∀ P ∈ kyFanSet ι j, (P * (A + c • 1)).trace = (P * A).trace + c * j := by
    intro P hP
    rw [Matrix.mul_add, trace_add, Matrix.mul_smul, Matrix.mul_one, trace_smul, hP.2.2,
      smul_eq_mul]
  apply le_antisymm
  · obtain ⟨P, hP, hPA⟩ := exists_mem_kyFanSet_trace_mul_eq hAc hj
    rw [← hPA, key P hP]
    linarith [trace_mul_le_kyFan hA hP]
  · obtain ⟨P, hP, hPA⟩ := exists_mem_kyFanSet_trace_mul_eq hA hj
    rw [← hPA, ← key P hP]
    exact trace_mul_le_kyFan hAc hP

theorem eigDesc_add_smul_one {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (c : ℝ) {k : ℕ}
    (hk : k < Fintype.card ι) : eigDesc (A + c • (1 : Matrix ι ι ℝ)) k = eigDesc A k + c := by
  have h1 := kyFan_succ (A + c • (1 : Matrix ι ι ℝ)) k
  have h2 := kyFan_succ A k
  rw [kyFan_add_smul_one hA c hk, kyFan_add_smul_one hA c hk.le] at h1
  push_cast at h1
  linarith

/-! ### Coordinate projections and one extra vector -/

namespace KyFan

/-- `diag(1_R) + |w⟩⟨w|/|w|²`. -/
def extProj (R : Finset ι) (w : ι → ℝ) : Matrix ι ι ℝ :=
  of fun i k => (if i = k ∧ i ∈ R then 1 else 0) + w i * w k / ∑ m, w m ^ 2

lemma quad_extProj (R : Finset ι) (w x : ι → ℝ) :
    star x ⬝ᵥ (extProj R w *ᵥ x) =
      ∑ i ∈ R, x i ^ 2 + (∑ i, w i * x i) ^ 2 / ∑ m, w m ^ 2 := by
  have hrow : ∀ i, ∑ k, (if i = k ∧ i ∈ R then (1 : ℝ) else 0) * x k =
      if i ∈ R then x i else 0 := fun i => by
    by_cases h : i ∈ R <;> simp [h]
  simp only [extProj, dotProduct, mulVec, star_trivial, of_apply, add_mul, Finset.sum_add_distrib,
    hrow, mul_add]
  congr 1
  · simp only [mul_ite, mul_zero, ← Finset.sum_filter, ← sq]
    exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  · rw [sq, Finset.sum_mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by ring

lemma mem_kyFanSet_extProj (R : Finset ι) {w : ι → ℝ} (hw : ∀ m ∈ R, w m = 0) (hw0 : w ≠ 0) :
    extProj R w ∈ kyFanSet ι (R.card + 1) := by
  have hs : 0 < ∑ m, w m ^ 2 := by
    obtain ⟨m, hm⟩ : ∃ m, w m ≠ 0 := by
      by_contra h; push Not at h; exact hw0 (funext h)
    exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨m, Finset.mem_univ _, by positivity⟩
  have hherm : (extProj R w).IsHermitian := by
    ext i k
    simp only [extProj, conjTranspose_apply, of_apply, star_trivial]
    congr 1
    · by_cases h : i = k
      · subst h; rfl
      · simp [h, Ne.symm h]
    · ring
  refine ⟨PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x => ?_, ?_, ?_⟩
  · rw [quad_extProj]; positivity
  · refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · rw [IsHermitian, conjTranspose_sub, conjTranspose_one, hherm.eq]
    · rw [sub_mulVec, one_mulVec, dotProduct_sub, quad_extProj, sub_nonneg]
      set T := Finset.univ.filter (· ∉ R)
      have hwx : ∑ i, w i * x i = ∑ i ∈ T, w i * x i := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ R)]
        rw [Finset.sum_eq_zero fun i hi => by rw [hw i (Finset.mem_filter.1 hi).2, zero_mul],
          zero_add]
      have hww : ∑ i, w i ^ 2 = ∑ i ∈ T, w i ^ 2 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ R)]
        rw [Finset.sum_eq_zero fun i hi => by rw [hw i (Finset.mem_filter.1 hi).2]; ring,
          zero_add]
      have hxx : star x ⬝ᵥ x = ∑ i ∈ R, x i ^ 2 + ∑ i ∈ T, x i ^ 2 := by
        simp only [dotProduct, star_trivial, ← sq]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ R)]
        congr 1; exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
      have cs := Finset.sum_mul_sq_le_sq_mul_sq T w x
      rw [hxx, hwx]
      rw [hww] at hs ⊢
      have : (∑ i ∈ T, w i * x i) ^ 2 / ∑ i ∈ T, w i ^ 2 ≤ ∑ i ∈ T, x i ^ 2 := by
        rw [div_le_iff₀ hs]; linarith
      linarith
  · simp only [extProj, trace, diag, of_apply, Finset.sum_add_distrib, ← Finset.sum_div]
    rw [Finset.sum_boole]
    have hR : (Finset.univ.filter fun x => True ∧ x ∈ R) = R := by ext; simp
    rw [hR]
    simp only [← sq]
    rw [div_self hs.ne']
    push_cast; ring

lemma trace_extProj_mul (R : Finset ι) (w : ι → ℝ) (A : Matrix ι ι ℝ) :
    (extProj R w * A).trace = ∑ m ∈ R, A m m + (w ⬝ᵥ (A *ᵥ w)) / ∑ m, w m ^ 2 := by
  simp only [extProj, trace, diag, Matrix.mul_apply, of_apply, add_mul, Finset.sum_add_distrib,
    ite_mul, one_mul, zero_mul]
  congr 1
  · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ R)]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter (· ∉ R)) fun i hi => by
      simp [(Finset.mem_filter.1 hi).2], add_zero]
    refine (Finset.sum_congr rfl fun i hi => ?_).trans (Finset.sum_congr (by ext; simp) fun _ _ => rfl)
    simp [(Finset.mem_filter.1 hi).2]
  · simp only [dotProduct, mulVec, Finset.mul_sum, Finset.sum_div]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

end KyFan

open KyFan in
/-- Adding one vector supported off a coordinate set: `Σ_{m ∈ R} A_mm + ⟨w, A w⟩/|w|² ≤
T_{|R|+1}(A)`. -/
theorem sum_diag_add_le_kyFan {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (R : Finset ι)
    {w : ι → ℝ} (hw : ∀ m ∈ R, w m = 0) (hw0 : w ≠ 0) :
    ∑ m ∈ R, A m m + (w ⬝ᵥ (A *ᵥ w)) / ∑ m, w m ^ 2 ≤ kyFan A (R.card + 1) := by
  rw [← trace_extProj_mul]
  exact trace_mul_le_kyFan hA (mem_kyFanSet_extProj R hw hw0)

/-- If a coordinate set `S` attains `T_{|S|}(A)`, it reduces `A`: `A_ik = 0` for `i ∈ S`,
`k ∉ S`. -/
theorem offdiag_eq_zero_of_sum_diag_eq_kyFan {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {S : Finset ι} (hS : ∑ m ∈ S, A m m = kyFan A S.card) {i k : ι} (hi : i ∈ S) (hk : k ∉ S) :
    A i k = 0 := by
  have hik : i ≠ k := fun h => hk (h ▸ hi)
  have hsym : A k i = A i k := by simpa using congrFun (congrFun hA.eq i) k
  by_contra hA0
  set c := (1 + A i i - A k k) / (2 * A i k)
  set w : ι → ℝ := fun m => if m = i then c else if m = k then 1 else 0
  have hw : ∀ m ∈ S.erase i, w m = 0 := fun m hm => by
    have h1 : m ≠ i := (Finset.mem_erase.1 hm).1
    have h2 : m ≠ k := fun h => hk (h ▸ (Finset.mem_erase.1 hm).2)
    simp [w, h1, h2]
  have hw0 : w ≠ 0 := fun h => by
    have := congrFun h k; simp [w, Ne.symm hik] at this
  have h := sum_diag_add_le_kyFan hA (S.erase i) hw hw0
  rw [Finset.card_erase_of_mem hi, Nat.sub_add_cancel (Finset.card_pos.2 ⟨i, hi⟩), ← hS,
    ← Finset.add_sum_erase S _ hi] at h
  have hww : ∑ m, w m ^ 2 = c ^ 2 + 1 := by
    have : ∀ m, w m ^ 2 = (if m = i then c ^ 2 else 0) + (if m = k then 1 else 0) := fun m => by
      by_cases h1 : m = i
      · subst h1; simp [w, hik]
      · by_cases h2 : m = k
        · subst h2; simp [w, h1]
        · simp [w, h1, h2]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hwAw : w ⬝ᵥ (A *ᵥ w) = c ^ 2 * A i i + 2 * c * A i k + A k k := by
    have hw' : w = c • Pi.single i 1 + Pi.single k 1 := by
      funext m
      by_cases h1 : m = i
      · subst h1; simp [w, hik]
      · by_cases h2 : m = k
        · subst h2; simp [w, h1]
        · simp [w, h1, h2]
    rw [hw']
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, mulVec_single, single_dotProduct, smul_eq_mul]
    simp only [Matrix.col_apply]
    simp [hsym]; ring
  rw [hww, hwAw] at h
  have hpos : 0 < c ^ 2 + 1 := by positivity
  have h2 : c ^ 2 * A i i + 2 * c * A i k + A k k ≤ A i i * (c ^ 2 + 1) := by
    have : (c ^ 2 * A i i + 2 * c * A i k + A k k) / (c ^ 2 + 1) ≤ A i i := by linarith
    rwa [div_le_iff₀ hpos] at this
  have h3 : 2 * c * A i k = 1 + A i i - A k k := by
    simp only [c]; field_simp
  nlinarith

end LTFixedRank
