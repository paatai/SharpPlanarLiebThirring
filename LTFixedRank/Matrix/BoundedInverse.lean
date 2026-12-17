import LTFixedRank.Matrix.SchurComplement

/-!
# Bounded inverses in weighted maximum norms via Cayley–Hamilton

* `exists_inv_eq_sum_pow`: if the eigenvalues of a real symmetric `d × d` matrix `A` satisfy
  `c ≤ |λᵢ| ≤ C` with `c > 0`, then `A⁻¹ = ∑_{k<d} aₖ Aᵏ` with
  `|aₖ| ≤ max C 1 ^ d * d.choose (d / 2) / c ^ d`.
* `abs_pow_mulVec_le`: if `|M i j| ≤ N i j` and `N ω ≤ C ω` entrywise for a positive weight `ω`,
  then `|z| ≤ β ω` implies `|Mᵏ z| ≤ Cᵏ β ω`.
* `abs_inv_mulVec_le`: combining both, `|z| ≤ β ω` implies `|M⁻¹ z| ≤ K β ω` with `K` depending
  only on `d`, `c`, the eigenvalue bound and the row constant `C`.
-/

open Matrix Polynomial

namespace LTFixedRank

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The constant of the Cayley–Hamilton inverse formula. -/
noncomputable def chConst (d : ℕ) (c C : ℝ) : ℝ := max C 1 ^ d * d.choose (d / 2) / c ^ d

lemma chConst_nonneg (d : ℕ) {c : ℝ} (hc : 0 < c) (C : ℝ) : 0 ≤ chConst d c C := by
  unfold chConst
  have : 0 ≤ max C 1 := le_max_of_le_right zero_le_one
  positivity

/-- **Cayley–Hamilton inverse with bounded coefficients.** -/
theorem exists_inv_eq_sum_pow {A : Matrix n n ℝ} (hA : A.IsHermitian) {c C : ℝ} (hc : 0 < c)
    (hlow : ∀ i, c ≤ |hA.eigenvalues i|) (hup : ∀ i, |hA.eigenvalues i| ≤ C) :
    ∃ a : ℕ → ℝ, A⁻¹ = ∑ k ∈ Finset.range (Fintype.card n), a k • A ^ k ∧
      ∀ k, |a k| ≤ chConst (Fintype.card n) c C := by
  set d := Fintype.card n
  set p := A.charpoly
  have hdeg : p.natDegree = d := charpoly_natDegree_eq_dim A
  have hdet : A.det = ∏ i, hA.eigenvalues i := by
    simpa using hA.det_eq_prod_eigenvalues
  have hdet_abs : c ^ d ≤ |A.det| := by
    rw [hdet, Finset.abs_prod]
    calc c ^ d = ∏ _i : n, c := by rw [Finset.prod_const, Finset.card_univ]
      _ ≤ _ := Finset.prod_le_prod₀ (by intros; exact hc.le) (by intros i _; exact hlow i)
  have hp0 : |p.coeff 0| = |A.det| := by
    rw [det_eq_sign_charpoly_coeff, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hdet0 : A.det ≠ 0 := by
    intro h; rw [h, abs_zero] at hdet_abs; exact absurd hdet_abs (not_le.2 (by positivity))
  have hp0ne : p.coeff 0 ≠ 0 := by
    intro h; rw [h, abs_zero] at hp0; exact hdet0 (abs_eq_zero.1 hp0.symm)
  have hcoeff : ∀ i, |p.coeff i| ≤ max C 1 ^ d * d.choose (d / 2) := by
    intro i
    have hsplit : Splits (p.map (RingHom.id ℝ)) := by
      rw [Polynomial.map_id]; exact hA.splits_charpoly
    have h := coeff_bdd_of_roots_le (RingHom.id ℝ) (charpoly_monic A) hsplit hdeg.le
      (B := C) (fun z hz => by
        rw [Polynomial.map_id, hA.roots_charpoly_eq_eigenvalues] at hz
        obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hz
        simpa using hup i) i
    simpa [Polynomial.map_id] using h
  refine ⟨fun k => -(p.coeff 0)⁻¹ * p.coeff (k + 1), ?_, fun k => ?_⟩
  · have hCH : aeval A p = 0 := aeval_self_charpoly A
    rw [aeval_eq_sum_range, hdeg, Finset.sum_range_succ'] at hCH
    simp only [pow_zero] at hCH
    set Q := ∑ k ∈ Finset.range d, p.coeff (k + 1) • A ^ k
    have hAQ : A * Q = -(p.coeff 0 • (1 : Matrix n n ℝ)) := by
      rw [Matrix.mul_sum]
      simp_rw [Matrix.mul_smul, ← pow_succ']
      exact eq_neg_of_add_eq_zero_left hCH
    have hinv : A⁻¹ * A = 1 := nonsing_inv_mul A (isUnit_iff_ne_zero.2 hdet0)
    calc A⁻¹ = A⁻¹ * (-(p.coeff 0)⁻¹ • (A * Q)) := by
          rw [hAQ, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hp0ne, one_smul,
            Matrix.mul_one]
      _ = -(p.coeff 0)⁻¹ • Q := by
          rw [Matrix.mul_smul, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
      _ = _ := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [smul_smul]
  · rw [abs_mul, abs_neg, abs_inv, chConst, hp0, inv_mul_eq_div]
    exact div_le_div₀ (by have : 0 ≤ max C 1 := le_max_of_le_right zero_le_one; positivity)
      (hcoeff _) (by positivity) hdet_abs

/-- Weighted maximum-norm bound for powers of a matrix dominated entrywise by `N` with
`N ω ≤ C ω`. -/
theorem abs_pow_mulVec_le {M N : Matrix n n ℝ} (hMN : ∀ i j, |M i j| ≤ N i j) {ω : n → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (hNω : ∀ i, (N *ᵥ ω) i ≤ C * ω i) {z : n → ℝ} {β : ℝ} (hβ : 0 ≤ β)
    (hz : ∀ i, |z i| ≤ β * ω i) (k : ℕ) : ∀ i, |(M ^ k *ᵥ z) i| ≤ C ^ k * β * ω i := by
  induction k with
  | zero => intro i; simpa using hz i
  | succ k ih =>
    intro i
    rw [pow_succ', ← mulVec_mulVec]
    set y := M ^ k *ᵥ z
    calc |(M *ᵥ y) i| ≤ ∑ j, |M i j| * |y j| := by
          simp only [mulVec, dotProduct]
          exact (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (by simp [abs_mul]))
      _ ≤ ∑ j, N i j * (C ^ k * β * ω j) := Finset.sum_le_sum fun j _ =>
          mul_le_mul (hMN i j) (ih j) (abs_nonneg _) ((abs_nonneg _).trans (hMN i j))
      _ = C ^ k * β * (N *ᵥ ω) i := by
          simp only [mulVec, dotProduct, Finset.mul_sum]; congr 1; ext j; ring
      _ ≤ C ^ k * β * (C * ω i) := mul_le_mul_of_nonneg_left (hNω i) (by positivity)
      _ = C ^ (k + 1) * β * ω i := by ring

/-- **Weighted bound for the inverse** (Cayley–Hamilton): with eigenvalues `c ≤ |λᵢ| ≤ Λ` and an
entrywise dominating matrix `N` with `N ω ≤ C ω`, `|z| ≤ β ω` implies
`|(M⁻¹ z) i| ≤ chConst d c Λ * (∑_{k<d} Cᵏ) * β * ω i`. -/
theorem abs_inv_mulVec_le {M N : Matrix n n ℝ} (hM : M.IsHermitian) {c Λ : ℝ} (hc : 0 < c)
    (hlow : ∀ i, c ≤ |hM.eigenvalues i|) (hup : ∀ i, |hM.eigenvalues i| ≤ Λ)
    (hMN : ∀ i j, |M i j| ≤ N i j) {ω : n → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hNω : ∀ i, (N *ᵥ ω) i ≤ C * ω i) {z : n → ℝ} {β : ℝ} (hβ : 0 ≤ β)
    (hz : ∀ i, |z i| ≤ β * ω i) (i : n) :
    |(M⁻¹ *ᵥ z) i| ≤
      chConst (Fintype.card n) c Λ * (∑ k ∈ Finset.range (Fintype.card n), C ^ k) * β * ω i := by
  obtain ⟨a, ha, hab⟩ := exists_inv_eq_sum_pow hM hc hlow hup
  rw [ha, sum_mulVec]
  simp only [Finset.sum_apply, smul_mulVec, Pi.smul_apply, smul_eq_mul]
  calc |∑ k ∈ Finset.range (Fintype.card n), a k * (M ^ k *ᵥ z) i|
      ≤ ∑ k ∈ Finset.range (Fintype.card n), |a k| * |(M ^ k *ᵥ z) i| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        simp [abs_mul]
    _ ≤ ∑ k ∈ Finset.range (Fintype.card n),
          chConst (Fintype.card n) c Λ * (C ^ k * β * ω i) :=
        Finset.sum_le_sum fun k _ => mul_le_mul (hab k)
          (abs_pow_mulVec_le hMN hC hNω hβ hz k i) (abs_nonneg _) (chConst_nonneg _ hc _)
    _ = _ := by
        rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul]; ring

end LTFixedRank
