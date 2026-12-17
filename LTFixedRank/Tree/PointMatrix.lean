import LTFixedRank.Tree.Pinching
import LTFixedRank.KRatio.Monotone
import LTFixedRank.Matrix.PerronFrobenius

/-!
# The bounded-width limit: the planar point-interaction matrix (interface)

Paper, Section 6.2, second part. For distinct points `P_1, …, P_n ∈ ℝ²` and logarithms `ℓ_i`,
`C(t)_{ii} = ℓ_i`, `C(t)_{ik} = K₀(e^t |P_i - P_k|)`. If the decreasingly ordered eigenvalues
cross at `λ_j(C(t_j)) = t_j` with `t_1 ≥ ⋯ ≥ t_n`, then `Σ_j t_j ≤ Σ_i ℓ_i`, strictly if
`n ≥ 2`. The proof uses the positive definiteness of `x ↦ K₀(e^s|x|)/K₀(e^t|x|)` (milestone
I12, `KRatio/*`), Ky Fan sums and Perron–Frobenius. Proof owned by milestone P19.
-/

open Matrix Finset

noncomputable section

namespace LTFixedRank

namespace PointMatrix

variable {m : ℕ}

lemma offdiag_pos (ℓ : Fin m → ℝ) {P : Fin m → EuclideanSpace ℝ (Fin 2)} (hP : Function.Injective P)
    (t : ℝ) {i k : Fin m} (h : i ≠ k) : 0 < pointMatrix ℓ P t i k := by
  simp only [pointMatrix, of_apply, h, ite_false]
  exact besselK0_pos (mul_pos (Real.exp_pos t) (norm_pos_iff.2 (sub_ne_zero.2 (hP.ne h))))

/-- A diagonal shift of a matrix with positive off-diagonal entries has positive entries. -/
lemma shift_pos {A : Matrix (Fin m) (Fin m) ℝ} (hoff : ∀ i k, i ≠ k → 0 < A i k) :
    ∀ i k, 0 < (A + (∑ i, |A i i| + 1) • (1 : Matrix (Fin m) (Fin m) ℝ)) i k := by
  intro i k
  by_cases h : i = k
  · subst h
    have h1 : |A i i| ≤ ∑ i, |A i i| :=
      Finset.single_le_sum (f := fun i => |A i i|) (fun j _ => abs_nonneg _) (mem_univ i)
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    linarith [neg_abs_le (A i i)]
  · simp [h, hoff i k h]

lemma eigDesc_one_lt_zero {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian)
    (hoff : ∀ i k, i ≠ k → 0 < A i k) (h2 : 2 ≤ m) : eigDesc A 1 < eigDesc A 0 := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  set c := ∑ i, |A i i| + 1
  have hA' := isHermitian_add_smul_one hA c
  have hlt := eigenvalues₀_one_lt_zero hA' (shift_pos hoff) (by simp; omega)
  have hc : (Fintype.card (Fin m)) = m := Fintype.card_fin m
  rw [← eigDesc_eq hA' (by simp; omega), ← eigDesc_eq hA' (by simp; omega),
    eigDesc_add_smul_one hA c (by simp; omega), eigDesc_add_smul_one hA c (by simp; omega)] at hlt
  linarith

lemma exists_pos_eigvec {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian)
    (hoff : ∀ i k, i ≠ k → 0 < A i k) (h1 : 1 ≤ m) :
    ∃ v : Fin m → ℝ, (∀ i, 0 < v i) ∧ A *ᵥ v = eigDesc A 0 • v := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  set c := ∑ i, |A i i| + 1
  have hA' := isHermitian_add_smul_one hA c
  obtain ⟨v, hv, hAv⟩ := perronFrobenius hA' (shift_pos hoff)
  refine ⟨v, hv, ?_⟩
  rw [← eigenvalues₀_zero_eq_topEig hA' (by simp; omega), ← eigDesc_eq hA' (by simp; omega),
    eigDesc_add_smul_one hA c (by simp; omega), add_mulVec, smul_mulVec, one_mulVec]
    at hAv
  funext i
  have := congrFun hAv i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
  linarith

end PointMatrix

open PointMatrix

theorem point_matrix_ineq {n : ℕ} (ℓ : Fin n → ℝ) (P : Fin n → EuclideanSpace ℝ (Fin 2))
    (hP : Function.Injective P) (t : Fin n → ℝ) (hanti : Antitone t)
    (hcross : ∀ i : Fin n, matEig (pointMatrix ℓ P (t i)) ((i : ℕ) + 1) = t i) :
    ∑ i, t i ≤ ∑ i, ℓ i ∧ (2 ≤ n → ∑ i, t i < ∑ i, ℓ i) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set τ : ℕ → ℝ := fun i => if h : i < m + 1 then t ⟨i, h⟩ else 0 with hτdef
  have hτ : ∀ i (h : i < m + 1), τ i = t ⟨i, h⟩ := fun i h => by
    simp only [τ]; rw [dite_eq_left h]
  set C : ℕ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := fun i => pointMatrix ℓ P (τ i)
  have hC : ∀ i, (C i).IsHermitian := fun i => pointMatrix_isHermitian ℓ P _
  set K : ℕ → ℕ → ℝ := fun i j => kyFan (C i) j
  have hK : ∀ i j, K i (j + 1) - K i j = eigDesc (C i) j := fun i j => by
    simp only [K, kyFan_succ]; ring
  have hcr : ∀ i (hi : i < m + 1), eigDesc (C i) i = τ i := fun i hi => by
    have h := hcross ⟨i, hi⟩
    rw [matEig_succ (pointMatrix_isHermitian ℓ P _), ← hτ i hi] at h
    exact h
  have hsum : ∑ i, t i = ∑ i ∈ range (m + 1), (K i (i + 1) - K i i) := by
    rw [Finset.sum_congr rfl fun i hi => (hK i i).trans (hcr i (mem_range.1 hi)),
      ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => (hτ i i.isLt).symm
  have hKtop : K m (m + 1) = ∑ i, ℓ i := by
    have := kyFan_card (pointMatrix_isHermitian ℓ P (τ m))
    simp only [Fintype.card_fin] at this
    simp only [K, C, this]
    simp [trace, pointMatrix]
  have hmono : ∀ i < m, τ (i + 1) ≤ τ i := fun i hi => by
    rw [hτ i (by omega), hτ (i + 1) (by omega)]
    exact hanti (Fin.mk_le_mk.2 (Nat.le_succ i))
  have hterm : ∀ i < m, K i (i + 1) - K (i + 1) (i + 1) ≤ 0 := fun i hi => by
    simp only [K, C]; linarith [kyFan_pointMatrix_le ℓ hP (hmono i hi) (i + 1)]
  have htel := sum_crossing_telescope K (by simp [K]) m
  have hle : ∑ i ∈ range m, (K i (i + 1) - K (i + 1) (i + 1)) ≤ 0 :=
    Finset.sum_nonpos fun i hi => hterm i (mem_range.1 hi)
  refine ⟨by linarith, fun h2 => ?_⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  -- the first bracket is strictly negative
  have hoff : ∀ j, ∀ i k : Fin (m' + 2), i ≠ k → 0 < C j i k := fun j i k h => offdiag_pos ℓ hP _ h
  have h01 : τ 1 < τ 0 := by
    refine lt_of_le_of_ne (hmono 0 (by omega)) fun heq => ?_
    have e0 := hcr 0 (by omega)
    have e1 := hcr 1 (by omega)
    have hCeq : C 1 = C 0 := by simp only [C, heq]
    rw [hCeq] at e1
    have := eigDesc_one_lt_zero (hC 0) (hoff 0) (by omega)
    rw [e0, e1, heq] at this
    exact lt_irrefl _ this
  obtain ⟨v, hv, hCv⟩ := exists_pos_eigvec (hC 0) (hoff 0) (by omega)
  have hvv : 0 < v ⬝ᵥ v := by
    simp only [dotProduct]
    exact Finset.sum_pos (fun i _ => mul_pos (hv i) (hv i)) univ_nonempty
  have hdiff : 0 < v ⬝ᵥ (C 1 *ᵥ v) - v ⬝ᵥ (C 0 *ᵥ v) := by
    rw [← dotProduct_sub, ← sub_mulVec]
    simp only [dotProduct, mulVec, Finset.mul_sum]
    have hent : ∀ i k, 0 ≤ v i * ((C 1 - C 0) i k * v k) := fun i k => by
      by_cases h : i = k
      · subst h; simp [C, pointMatrix]
      · have hd : 0 < ‖P i - P k‖ := norm_pos_iff.2 (sub_ne_zero.2 (hP.ne h))
        have : besselK0 (Real.exp (τ 0) * ‖P i - P k‖) < besselK0 (Real.exp (τ 1) * ‖P i - P k‖) :=
          besselK0_strictAntiOn (mul_pos (Real.exp_pos _) hd) (mul_pos (Real.exp_pos _) hd)
            (mul_lt_mul_of_pos_right (Real.exp_lt_exp.2 h01) hd)
        have : 0 < (C 1 - C 0) i k := by
          rw [Matrix.sub_apply]; simp only [C, pointMatrix, of_apply, h, ite_false]; linarith
        exact mul_nonneg (hv i).le (mul_nonneg this.le (hv k).le)
    refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun k _ => hent i k)
      ⟨0, mem_univ _, Finset.sum_pos' (fun k _ => hent 0 k) ⟨1, mem_univ _, ?_⟩⟩
    have h : (0 : Fin (m' + 2)) ≠ 1 := by simp
    have hd : 0 < ‖P 0 - P 1‖ := norm_pos_iff.2 (sub_ne_zero.2 (hP.ne h))
    have : besselK0 (Real.exp (τ 0) * ‖P 0 - P 1‖) < besselK0 (Real.exp (τ 1) * ‖P 0 - P 1‖) :=
      besselK0_strictAntiOn (mul_pos (Real.exp_pos _) hd) (mul_pos (Real.exp_pos _) hd)
        (mul_lt_mul_of_pos_right (Real.exp_lt_exp.2 h01) hd)
    have : 0 < (C 1 - C 0) 0 1 := by
      rw [Matrix.sub_apply]; simp only [C, pointMatrix, of_apply, h, ite_false]; linarith
    exact mul_pos (hv 0) (mul_pos this (hv 1))
  have hC0 : v ⬝ᵥ (C 0 *ᵥ v) = eigDesc (C 0) 0 * (v ⬝ᵥ v) := by
    rw [hCv, dotProduct_smul, smul_eq_mul]
  have hC1 := dotProduct_mulVec_le_eigDesc_zero (hC 1) v
  have hfirst : K 0 1 - K 1 1 < 0 := by
    have e0 : K 0 1 = eigDesc (C 0) 0 := by simp [K, kyFan_succ]
    have e1 : K 1 1 = eigDesc (C 1) 0 := by simp [K, kyFan_succ]
    rw [e0, e1, sub_neg]
    by_contra hcon
    push Not at hcon
    nlinarith
  have hsplit : ∑ i ∈ range (m' + 1), (K i (i + 1) - K (i + 1) (i + 1)) ≤ K 0 1 - K 1 1 := by
    rw [Finset.sum_range_succ']
    have : ∑ i ∈ range m', (K (i + 1) (i + 1 + 1) - K (i + 1 + 1) (i + 1 + 1)) ≤ 0 :=
      Finset.sum_nonpos fun i hi => hterm (i + 1) (by simp at hi; omega)
    simp only [zero_add] at this ⊢
    linarith
  linarith

end LTFixedRank
