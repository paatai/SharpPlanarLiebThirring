import LTFixedRank.Matrix.Rayleigh

/-!
# Perron–Frobenius for real symmetric matrices with positive entries

For a real symmetric matrix `A` with all entries positive (on a nonempty index type):
* `perronFrobenius`: the top eigenvalue `topEig hA` has an eigenvector with positive entries;
* `eq_smul_of_mulVec_eq_topEig`: every eigenvector for `topEig hA` is a multiple of it;
* `card_eigenvalues_eq_topEig`: the top eigenvalue is simple;
* `eigenvalues₀_one_lt_zero`: with at least two indices, the second sorted eigenvalue is strictly
  below the first.
-/

open Matrix

namespace LTFixedRank

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {A : Matrix n n ℝ}

/-- The largest eigenvalue of a real symmetric matrix. -/
noncomputable def topEig (hA : A.IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues

variable (hA : A.IsHermitian)

include hA in
lemma eigenvalues_le_topEig (i : n) : hA.eigenvalues i ≤ topEig hA :=
  Finset.le_sup' _ (Finset.mem_univ i)

include hA in
lemma exists_eigenvalues_eq_topEig : ∃ i, hA.eigenvalues i = topEig hA := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hA.eigenvalues
  exact ⟨i, hi.symm⟩

/-- Entrywise absolute value of a vector. -/
def absVec (w : n → ℝ) : n → ℝ := fun i => |w i|

omit [DecidableEq n] [Nonempty n] in
lemma absVec_dotProduct_self (w : n → ℝ) : absVec w ⬝ᵥ absVec w = w ⬝ᵥ w := by
  simp only [dotProduct, absVec, abs_mul_abs_self]

omit [DecidableEq n] [Nonempty n] in
lemma dotProduct_mulVec_le_absVec (hpos : ∀ i j, 0 ≤ A i j) (w : n → ℝ) :
    w ⬝ᵥ A *ᵥ w ≤ absVec w ⬝ᵥ A *ᵥ absVec w := by
  simp only [dotProduct, mulVec, absVec, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have h1 : w i * (A i j * w j) = A i j * (w i * w j) := by ring
  have h2 : |w i| * (A i j * |w j|) = A i j * (|w i| * |w j|) := by ring
  rw [h1, h2]
  refine mul_le_mul_of_nonneg_left ?_ (hpos i j)
  rw [← abs_mul]; exact le_abs_self _

include hA in
/-- For a matrix with nonnegative entries, the absolute value of a top eigenvector is again a top
eigenvector. -/
lemma mulVec_absVec_eq (hpos : ∀ i j, 0 ≤ A i j) {w : n → ℝ}
    (hw : A *ᵥ w = topEig hA • w) : A *ᵥ absVec w = topEig hA • absVec w := by
  refine mulVec_eq_of_dotProduct_mulVec_eq hA (eigenvalues_le_topEig hA) (le_antisymm
    (dotProduct_mulVec_le hA (eigenvalues_le_topEig hA) _) ?_)
  calc topEig hA * (absVec w ⬝ᵥ absVec w) = w ⬝ᵥ A *ᵥ w := by
        rw [absVec_dotProduct_self, hw, dotProduct_smul, smul_eq_mul]
    _ ≤ _ := dotProduct_mulVec_le_absVec hpos w

include hA in
/-- A top eigenvector of a matrix with positive entries has no zero entry, and the top eigenvalue
is positive. -/
lemma topEig_pos_and_ne_zero (hpos : ∀ i j, 0 < A i j) {w : n → ℝ} (hw0 : w ≠ 0)
    (hw : A *ᵥ w = topEig hA • w) : 0 < topEig hA ∧ ∀ i, w i ≠ 0 := by
  have habs := mulVec_absVec_eq hA (fun i j => (hpos i j).le) hw
  obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
    by_contra h; push Not at h; exact hw0 (funext h)
  have hApos : ∀ i, 0 < (A *ᵥ absVec w) i := by
    intro i
    simp only [mulVec, dotProduct, absVec]
    refine Finset.sum_pos' (fun k _ => mul_nonneg (hpos i k).le (abs_nonneg _))
      ⟨j, Finset.mem_univ _, mul_pos (hpos i j) (abs_pos.2 hj)⟩
  have key : ∀ i, 0 < topEig hA * |w i| := fun i => by
    have := hApos i; rw [habs] at this; simpa [absVec] using this
  have hμ : 0 < topEig hA := by
    have := key j
    by_contra hle
    push Not at hle
    have : topEig hA * |w j| ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (abs_nonneg _)
    linarith
  refine ⟨hμ, fun i hi => ?_⟩
  have := key i; rw [hi, abs_zero, mul_zero] at this; exact lt_irrefl _ this

include hA in
/-- **Perron–Frobenius** (symmetric case): the top eigenvalue has a positive eigenvector. -/
theorem perronFrobenius (hpos : ∀ i j, 0 < A i j) :
    ∃ v : n → ℝ, (∀ i, 0 < v i) ∧ A *ᵥ v = topEig hA • v := by
  obtain ⟨i, hi⟩ := exists_eigenvalues_eq_topEig hA
  have hw : A *ᵥ eigBasis hA i = topEig hA • eigBasis hA i := by
    rw [mulVec_eigBasis, hi]
  refine ⟨absVec (eigBasis hA i), fun k => ?_, mulVec_absVec_eq hA (fun i j => (hpos i j).le) hw⟩
  exact abs_pos.2 ((topEig_pos_and_ne_zero hA hpos (eigBasis_ne_zero hA i) hw).2 k)

include hA in
/-- The top eigenvalue is positive. -/
lemma topEig_pos (hpos : ∀ i j, 0 < A i j) : 0 < topEig hA := by
  obtain ⟨i, hi⟩ := exists_eigenvalues_eq_topEig hA
  exact (topEig_pos_and_ne_zero hA hpos (eigBasis_ne_zero hA i)
    (by rw [mulVec_eigBasis, hi])).1

include hA in
/-- Every top eigenvector is a multiple of a given positive top eigenvector. -/
theorem eq_smul_of_mulVec_eq_topEig (hpos : ∀ i j, 0 < A i j) {v w : n → ℝ}
    (hv : ∀ i, 0 < v i) (hAv : A *ᵥ v = topEig hA • v) (hw : A *ᵥ w = topEig hA • w) :
    ∃ c : ℝ, w = c • v := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  refine ⟨w i₀ / v i₀, ?_⟩
  by_contra hne
  have hu0 : w - (w i₀ / v i₀) • v ≠ 0 := sub_ne_zero.2 hne
  have hu : A *ᵥ (w - (w i₀ / v i₀) • v) = topEig hA • (w - (w i₀ / v i₀) • v) := by
    rw [mulVec_sub, mulVec_smul, hw, hAv, smul_sub, smul_comm]
  have := (topEig_pos_and_ne_zero hA hpos hu0 hu).2 i₀
  apply this
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [(hv i₀).ne']
  ring

include hA in
/-- **Simplicity** of the top eigenvalue. -/
theorem card_eigenvalues_eq_topEig (hpos : ∀ i j, 0 < A i j) :
    (Finset.univ.filter fun i => hA.eigenvalues i = topEig hA).card = 1 := by
  obtain ⟨v, hv, hAv⟩ := perronFrobenius hA hpos
  obtain ⟨i, hi⟩ := exists_eigenvalues_eq_topEig hA
  rw [Finset.card_eq_one]
  refine ⟨i, Finset.eq_singleton_iff_unique_mem.2 ⟨by simpa using hi, fun j hj => ?_⟩⟩
  rw [Finset.mem_filter] at hj
  by_contra hji
  have hvi := eq_smul_of_mulVec_eq_topEig hA hpos hv hAv (w := eigBasis hA i)
    (by rw [mulVec_eigBasis, hi])
  have hvj := eq_smul_of_mulVec_eq_topEig hA hpos hv hAv (w := eigBasis hA j)
    (by rw [mulVec_eigBasis, hj.2])
  obtain ⟨c, hc⟩ := hvi
  obtain ⟨d, hd⟩ := hvj
  have h0 := eigBasis_dotProduct hA j i
  rw [ite_eq_right_iff.2 fun h => absurd h hji] at h0
  have hii := eigBasis_dotProduct hA i i
  have hjj := eigBasis_dotProduct hA j j
  simp only [ite_true] at hii hjj
  rw [hc] at hii; rw [hd] at hjj; rw [hc, hd] at h0
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul] at hii hjj h0
  have hvv : v ⬝ᵥ v ≠ 0 := by
    intro h; rw [h] at hii; simp at hii
  have hc0 : c ≠ 0 := by rintro rfl; simp at hii
  have hd0 : d ≠ 0 := by rintro rfl; simp at hjj
  exact (mul_ne_zero hc0 (mul_ne_zero hd0 hvv)) h0

include hA in
lemma eigenvalues₀_zero_eq_topEig (h : 0 < Fintype.card n) :
    hA.eigenvalues₀ ⟨0, h⟩ = topEig hA := by
  apply le_antisymm
  · have : hA.eigenvalues₀ ⟨0, h⟩ =
        hA.eigenvalues ((Fintype.equivOfCardEq (Fintype.card_fin _)) ⟨0, h⟩) := by
      simp [IsHermitian.eigenvalues]
    rw [this]; exact eigenvalues_le_topEig hA _
  · obtain ⟨i, hi⟩ := exists_eigenvalues_eq_topEig hA
    rw [← hi]
    exact hA.eigenvalues₀_antitone (Fin.zero_le _)

include hA in
/-- With at least two indices, the second largest eigenvalue is strictly smaller than the top
one. -/
theorem eigenvalues₀_one_lt_zero (hpos : ∀ i j, 0 < A i j) (h : 1 < Fintype.card n) :
    hA.eigenvalues₀ ⟨1, h⟩ < hA.eigenvalues₀ ⟨0, by omega⟩ := by
  rw [eigenvalues₀_zero_eq_topEig hA]
  refine lt_of_le_of_ne ?_ fun heq => ?_
  · rw [← eigenvalues₀_zero_eq_topEig hA (by omega)]
    exact hA.eigenvalues₀_antitone (Fin.zero_le _)
  · have hcard := card_eigenvalues_eq_topEig hA hpos
    set e := Fintype.equivOfCardEq (α := Fin (Fintype.card n)) (β := n) (Fintype.card_fin _)
    have hval : ∀ k, hA.eigenvalues (e k) = hA.eigenvalues₀ k := by
      intro k; simp [IsHermitian.eigenvalues, e]
    have h0 := eigenvalues₀_zero_eq_topEig hA (by omega)
    have hsub : ({e ⟨0, by omega⟩, e ⟨1, h⟩} : Finset n) ⊆
        Finset.univ.filter fun i => hA.eigenvalues i = topEig hA := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hval, h0]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hval, heq]
    have := Finset.card_le_card hsub
    rw [hcard, Finset.card_pair (fun h' => by simpa using e.injective h')] at this
    omega

end LTFixedRank
