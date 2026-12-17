import LTFixedRank.Matrix.BoundedInverse
import LTFixedRank.Matrix.Rayleigh

/-!
# The matrix inverse under the margins (paper, Section 3.2)

Index set `ι` (the discs). With depths `τ`, disc values `B_i = K(A_i)`, the interaction matrix `K`
(`K_ij = K(|x_i - x_j|)`, zero diagonal), `J = diag B + K` and `H = diag τ + K`, assume the margins
`τ_i - B_i ≥ δ τ_i`, `B_i - K_ij ≥ δ τ_i` (`j ≠ i`), and a positive semidefinite matrix `J⁰` (the
twice disc-averaged free kernel) with `|J⁰ - J| ≤ ε J` entrywise, `#ι ε ≤ δ/2`. Then:

* `marginM_eigen_bounds`: `M = Z^{-1/2} H Z^{-1/2}` (`Z = diag τ`) has eigenvalues in `[δ/2, #ι]`;
* `abs_marginH_inv_mulVec_le`: `H` is invertible and, for a weight `β` obeying the row
  bound `(rowpath)` `∑_j K_ij β_j / τ_j ≤ C₂ β_i`, `|e| ≤ s β` implies
  `|(H⁻¹ e)_i| ≤ marginConst #ι δ C₂ · s β_i / τ_i` (no sign condition on `β` is needed).

The second statement is the paper's `|e_i| ≤ b_i(y) ⟹ |(H⁻¹e)_i| ≤ C_n b_i(y)/τ_i`, obtained from
Cayley–Hamilton (`abs_inv_mulVec_le`) applied to `M` with the weight `ω_i = β_i / √τ_i`.
-/

open Matrix Finset

noncomputable section

namespace LTFixedRank

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `H = diag τ + K`. -/
def marginH (τ : ι → ℝ) (K : Matrix ι ι ℝ) : Matrix ι ι ℝ := diagonal τ + K

/-- `Z^{-1/2}`. -/
def invSqrtDiag (τ : ι → ℝ) : Matrix ι ι ℝ := diagonal fun i => (Real.sqrt (τ i))⁻¹

/-- `M = Z^{-1/2} H Z^{-1/2}`. -/
def marginM (τ : ι → ℝ) (K : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  invSqrtDiag τ * marginH τ K * invSqrtDiag τ

/-- The constant of the weighted inverse bound. -/
def marginConst (d : ℕ) (δ C₂ : ℝ) : ℝ :=
  chConst d (δ / 2) d * ∑ k ∈ range d, (1 + C₂) ^ k

lemma marginM_apply (τ : ι → ℝ) (K : Matrix ι ι ℝ) (i j : ι) :
    marginM τ K i j = marginH τ K i j * (Real.sqrt (τ i))⁻¹ * (Real.sqrt (τ j))⁻¹ := by
  simp only [marginM, invSqrtDiag, diagonal_mul, mul_diagonal]; ring

omit [Fintype ι] in
lemma marginH_apply (τ : ι → ℝ) (K : Matrix ι ι ℝ) (i j : ι) :
    marginH τ K i j = (if i = j then τ i else 0) + K i j := by
  simp [marginH, diagonal_apply]

/-- The entries of `J = diag B + K`. -/
def jEntry (B : ι → ℝ) (K : Matrix ι ι ℝ) (i j : ι) : ℝ := (if i = j then B i else 0) + K i j

omit [DecidableEq ι] in
lemma dotProduct_mulVec_eq_sum_sum (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ A *ᵥ x = ∑ i, ∑ j, x i * A i j * x j := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [DecidableEq ι] in
lemma sum_abs_sq_le_card (x : ι → ℝ) :
    (∑ i, |x i|) ^ 2 ≤ Fintype.card ι * ∑ i, x i ^ 2 := by
  have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι)) (f := fun i => |x i|)
  simpa [sq_abs] using this

section Margins

variable {τ B : ι → ℝ} {K J₀ : Matrix ι ι ℝ} {δ ε : ℝ}

/-- Hypotheses of the margin lemma. -/
structure MarginHyp (τ B : ι → ℝ) (K J₀ : Matrix ι ι ℝ) (δ ε : ℝ) : Prop where
  τ_pos : ∀ i, 0 < τ i
  B_nonneg : ∀ i, 0 ≤ B i
  K_symm : ∀ i j, K i j = K j i
  K_nonneg : ∀ i j, 0 ≤ K i j
  K_diag : ∀ i, K i i = 0
  margin₁ : ∀ i, δ * τ i ≤ τ i - B i
  margin₂ : ∀ i j, i ≠ j → δ * τ i ≤ B i - K i j
  J₀_psd : J₀.PosSemidef
  J₀_close : ∀ i j, |J₀ i j - jEntry B K i j| ≤ ε * jEntry B K i j
  δ_pos : 0 < δ
  ε_nonneg : 0 ≤ ε
  ε_small : Fintype.card ι * ε ≤ δ / 2

namespace MarginHyp

variable (h : MarginHyp τ B K J₀ δ ε)
include h

lemma sqrt_pos (i : ι) : 0 < Real.sqrt (τ i) := Real.sqrt_pos.2 (h.τ_pos i)

/-- Writing `τ_j = a²` with `a = √τ_j > 0`, so that `√τ_j` can be rewritten to `a`. -/
lemma sqrt_eq (j : ι) : ∃ a, 0 < a ∧ τ j = a * a ∧ Real.sqrt (τ j) = a :=
  ⟨Real.sqrt (τ j), h.sqrt_pos j, (Real.mul_self_sqrt (h.τ_pos j).le).symm, rfl⟩

lemma K_le_left (i j : ι) : K i j ≤ τ i := by
  by_cases hij : i = j
  · subst hij; rw [h.K_diag]; exact (h.τ_pos i).le
  · have h1 := h.margin₂ i j hij
    have h2 := h.margin₁ i
    nlinarith [h.τ_pos i, h.δ_pos]

/-- `K_ij ≤ √τ_i √τ_j`. -/
lemma K_le_sqrt (i j : ι) : K i j ≤ Real.sqrt (τ i) * Real.sqrt (τ j) := by
  rw [← Real.sqrt_mul (h.τ_pos i).le]
  refine Real.le_sqrt_of_sq_le ?_
  have h1 := h.K_le_left i j
  have h2 : K i j ≤ τ j := by rw [h.K_symm]; exact h.K_le_left j i
  have h0 := h.K_nonneg i j
  nlinarith

lemma B_le (i : ι) : B i ≤ τ i := by
  have := h.margin₁ i; nlinarith [h.τ_pos i, h.δ_pos]

/-- The entries of `J = diag B + K` are nonnegative and at most `√τ_i √τ_j`. -/
lemma J_bounds (i j : ι) :
    0 ≤ jEntry B K i j ∧ jEntry B K i j ≤ Real.sqrt (τ i) * Real.sqrt (τ j) := by
  rw [jEntry]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, h.K_diag, add_zero, Real.mul_self_sqrt (h.τ_pos i).le]
    exact ⟨h.B_nonneg i, h.B_le i⟩
  · rw [if_neg hij, zero_add]; exact ⟨h.K_nonneg i j, h.K_le_sqrt i j⟩

lemma marginM_diag (i : ι) : marginM τ K i i = 1 := by
  rw [marginM_apply, marginH_apply, if_pos rfl, h.K_diag, add_zero, mul_assoc,
    ← mul_inv, Real.mul_self_sqrt (h.τ_pos i).le, mul_inv_cancel₀ (h.τ_pos i).ne']

lemma marginM_nonneg (i j : ι) : 0 ≤ marginM τ K i j := by
  rw [marginM_apply, marginH_apply]
  have := h.sqrt_pos i; have := h.sqrt_pos j
  have : 0 ≤ (if i = j then τ i else 0) := by split_ifs <;> linarith [h.τ_pos i]
  have := h.K_nonneg i j
  positivity

lemma marginM_le_one (i j : ι) : marginM τ K i j ≤ 1 := by
  by_cases hij : i = j
  · subst hij; rw [h.marginM_diag]
  · rw [marginM_apply, marginH_apply, if_neg hij, zero_add, mul_assoc, ← mul_inv,
      ← div_eq_mul_inv, div_le_one (mul_pos (h.sqrt_pos i) (h.sqrt_pos j))]
    exact h.K_le_sqrt i j

lemma marginM_isHermitian : (marginM τ K).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, star_trivial, marginM_apply, marginH_apply, h.K_symm j i]
  by_cases hij : i = j
  · subst hij; rfl
  · rw [if_neg hij, if_neg (Ne.symm hij)]; ring

/-- The quadratic form of `M` is at least `δ/2`. -/
lemma le_dotProduct_marginM (x : ι → ℝ) :
    δ / 2 * (x ⬝ᵥ x) ≤ x ⬝ᵥ marginM τ K *ᵥ x := by
  obtain ⟨y, hxy⟩ : ∃ y : ι → ℝ, ∀ i, x i = Real.sqrt (τ i) * y i :=
    ⟨fun i => x i * (Real.sqrt (τ i))⁻¹, fun i => by field_simp [(h.sqrt_pos i).ne']⟩
  have hpsd : 0 ≤ ∑ i, ∑ j, y i * J₀ i j * y j := by
    have := h.J₀_psd.dotProduct_mulVec_nonneg y
    simpa [dotProduct_mulVec_eq_sum_sum] using this
  -- termwise lower bound
  have hterm : ∀ i j, y i * J₀ i j * y j + (if i = j then (τ i - B i) * y i ^ 2 else 0) -
      ε * (|x i| * |x j|) ≤ x i * marginM τ K i j * x j := by
    intro i j
    have hM : x i * marginM τ K i j * x j = y i * marginH τ K i j * y j := by
      rw [marginM_apply, hxy i, hxy j]
      field_simp [(h.sqrt_pos i).ne', (h.sqrt_pos j).ne']
    have hHJ : marginH τ K i j =
        jEntry B K i j + (if i = j then τ i - B i else 0) := by
      rw [marginH_apply, jEntry]
      split_ifs with hij
      · subst hij; ring
      · ring
    rw [hM, hHJ]
    have hJb := h.J_bounds i j
    have hcl := h.J₀_close i j
    have h1 : |y i * (J₀ i j - jEntry B K i j) * y j| ≤ ε * (|x i| * |x j|) := by
      rw [abs_mul, abs_mul]
      calc |y i| * |J₀ i j - jEntry B K i j| * |y j|
          ≤ |y i| * (ε * jEntry B K i j) * |y j| := by gcongr
        _ ≤ |y i| * (ε * (Real.sqrt (τ i) * Real.sqrt (τ j))) * |y j| := by
            gcongr; exact h.ε_nonneg; exact hJb.2
        _ = ε * (|x i| * |x j|) := by
            rw [hxy i, hxy j, abs_mul, abs_mul, abs_of_pos (h.sqrt_pos i),
              abs_of_pos (h.sqrt_pos j)]; ring
    have h2 := le_abs_self (y i * (J₀ i j - jEntry B K i j) * y j)
    split_ifs with hij
    · subst hij
      have key : y i * (jEntry B K i i + (τ i - B i)) * y i =
          y i * J₀ i i * y i + (τ i - B i) * y i ^ 2 -
            y i * (J₀ i i - jEntry B K i i) * y i := by ring
      linarith
    · have key : y i * (jEntry B K i j + 0) * y j =
          y i * J₀ i j * y j - y i * (J₀ i j - jEntry B K i j) * y j := by ring
      linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ univ) =>
    Finset.sum_le_sum fun j (_ : j ∈ univ) => hterm i j
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, if_true] at hsum
  rw [dotProduct_mulVec_eq_sum_sum]
  have hdiag : δ * (x ⬝ᵥ x) ≤ ∑ i, (τ i - B i) * y i ^ 2 := by
    rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := h.margin₁ i
    have e : x i * x i = τ i * y i ^ 2 := by
      rw [hxy i, show Real.sqrt (τ i) * y i * (Real.sqrt (τ i) * y i) =
        Real.sqrt (τ i) ^ 2 * y i ^ 2 by ring, Real.sq_sqrt (h.τ_pos i).le]
    rw [e]; nlinarith [sq_nonneg (y i)]
  have hcross : ∑ i, ∑ j, ε * (|x i| * |x j|) ≤ δ / 2 * (x ⬝ᵥ x) := by
    have e : ∑ i, ∑ j, ε * (|x i| * |x j|) = ε * (∑ i, |x i|) ^ 2 := by
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    rw [e]
    have hxx : x ⬝ᵥ x = ∑ i, x i ^ 2 := by simp [dotProduct, sq]
    calc ε * (∑ i, |x i|) ^ 2 ≤ ε * (Fintype.card ι * ∑ i, x i ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_abs_sq_le_card x) h.ε_nonneg
      _ = (Fintype.card ι * ε) * ∑ i, x i ^ 2 := by ring
      _ ≤ δ / 2 * (x ⬝ᵥ x) := by
          rw [hxx]; exact mul_le_mul_of_nonneg_right h.ε_small
            (Finset.sum_nonneg fun i _ => sq_nonneg _)
  linarith

/-- The quadratic form of `M` is at most `#ι`. -/
lemma abs_dotProduct_marginM_le (x : ι → ℝ) :
    |x ⬝ᵥ marginM τ K *ᵥ x| ≤ Fintype.card ι * (x ⬝ᵥ x) := by
  rw [dotProduct_mulVec_eq_sum_sum]
  have hxx : x ⬝ᵥ x = ∑ i, x i ^ 2 := by simp [dotProduct, sq]
  calc |∑ i, ∑ j, x i * marginM τ K i j * x j|
      ≤ ∑ i, ∑ j, |x i| * |x j| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_))
        rw [abs_mul, abs_mul, abs_of_nonneg (h.marginM_nonneg i j)]
        have := h.marginM_le_one i j
        have := abs_nonneg (x i); have := abs_nonneg (x j)
        nlinarith [mul_nonneg (abs_nonneg (x i)) (abs_nonneg (x j))]
    _ = (∑ i, |x i|) ^ 2 := by
        rw [sq, Finset.sum_mul_sum]
    _ ≤ _ := by rw [hxx]; exact sum_abs_sq_le_card x

omit h in
lemma eigenvalue_eq_dotProduct {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (k : ι) :
    hA.eigenvalues k = eigBasis hA k ⬝ᵥ A *ᵥ eigBasis hA k := by
  rw [eigBasis_apply, hA.mulVec_eigenvectorBasis, dotProduct_smul, ← eigBasis_apply,
    eigBasis_dotProduct, if_pos rfl, smul_eq_mul, mul_one]

omit h in
lemma eigBasis_self_dot {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (k : ι) :
    eigBasis hA k ⬝ᵥ eigBasis hA k = 1 := by
  rw [eigBasis_dotProduct, if_pos rfl]

/-- **Eigenvalue bounds** `δ/2 ≤ λ_k(M) ≤ #ι`. -/
theorem marginM_eigen_bounds (k : ι) :
    δ / 2 ≤ h.marginM_isHermitian.eigenvalues k ∧
      |h.marginM_isHermitian.eigenvalues k| ≤ Fintype.card ι := by
  have hv := eigBasis_self_dot h.marginM_isHermitian k
  rw [eigenvalue_eq_dotProduct h.marginM_isHermitian k]
  refine ⟨?_, ?_⟩
  · have := h.le_dotProduct_marginM (eigBasis h.marginM_isHermitian k)
    rwa [hv, mul_one] at this
  · have := h.abs_dotProduct_marginM_le (eigBasis h.marginM_isHermitian k)
    rwa [hv, mul_one] at this

lemma marginM_det_ne_zero : (marginM τ K).det ≠ 0 := by
  rw [h.marginM_isHermitian.det_eq_prod_eigenvalues]
  refine Finset.prod_ne_zero_iff.2 fun k _ => ?_
  have := (h.marginM_eigen_bounds k).1
  have : (0 : ℝ) < h.marginM_isHermitian.eigenvalues k := by linarith [h.δ_pos]
  exact_mod_cast this.ne'

lemma sqrtDiag_mul_invSqrtDiag :
    diagonal (fun i => Real.sqrt (τ i)) * invSqrtDiag τ = 1 := by
  rw [invSqrtDiag, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; ext i; exact mul_inv_cancel₀ (h.sqrt_pos i).ne'

lemma invSqrtDiag_mul_sqrtDiag :
    invSqrtDiag τ * diagonal (fun i => Real.sqrt (τ i)) = 1 := by
  rw [invSqrtDiag, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; ext i; exact inv_mul_cancel₀ (h.sqrt_pos i).ne'

lemma marginH_det_ne_zero : (marginH τ K).det ≠ 0 := by
  intro h0
  have := h.marginM_det_ne_zero
  rw [marginM, det_mul, det_mul, h0] at this
  simp at this

/-- **Weighted inverse bound under the margins.** -/
theorem abs_marginH_inv_mulVec_le {C₂ : ℝ} (hC₂ : 0 ≤ C₂) {β : ι → ℝ}
    (hrow : ∀ i, ∑ j, K i j * β j / τ j ≤ C₂ * β i) {e : ι → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (he : ∀ i, |e i| ≤ s * β i) (i : ι) :
    |((marginH τ K)⁻¹ *ᵥ e) i| ≤ marginConst (Fintype.card ι) δ C₂ * s * β i / τ i := by
  set M := marginM τ K
  set D := invSqrtDiag τ
  set E : Matrix ι ι ℝ := diagonal fun i => Real.sqrt (τ i)
  set H := marginH τ K
  set ω : ι → ℝ := fun i => β i / Real.sqrt (τ i) with hω
  set z := D *ᵥ e
  set v := H⁻¹ *ᵥ e
  have hHu : IsUnit H.det := isUnit_iff_ne_zero.2 h.marginH_det_ne_zero
  have hMu : IsUnit M.det := isUnit_iff_ne_zero.2 h.marginM_det_ne_zero
  -- `M (E v) = z`
  have hMEv : M *ᵥ (E *ᵥ v) = z := by
    simp only [M, marginM, mulVec_mulVec, v, z, D, H]
    rw [Matrix.mul_assoc (invSqrtDiag τ * marginH τ K), ← Matrix.mul_assoc (invSqrtDiag τ) E,
      h.invSqrtDiag_mul_sqrtDiag, Matrix.one_mul, Matrix.mul_assoc, mul_nonsing_inv _ hHu,
      Matrix.mul_one]
  have hEv : E *ᵥ v = M⁻¹ *ᵥ z := by
    calc E *ᵥ v = (M⁻¹ * M) *ᵥ (E *ᵥ v) := by rw [nonsing_inv_mul _ hMu, one_mulVec]
      _ = M⁻¹ *ᵥ z := by rw [← mulVec_mulVec, hMEv]
  have hvi : v i = (M⁻¹ *ᵥ z) i / Real.sqrt (τ i) := by
    rw [← hEv]; simp only [E, mulVec_diagonal]; field_simp [(h.sqrt_pos i).ne']
  -- hypotheses of the Cayley–Hamilton bound
  have hlow : ∀ k, δ / 2 ≤ |h.marginM_isHermitian.eigenvalues k| := fun k =>
    (h.marginM_eigen_bounds k).1.trans (le_abs_self _)
  have hup : ∀ k, |h.marginM_isHermitian.eigenvalues k| ≤ Fintype.card ι := fun k =>
    (h.marginM_eigen_bounds k).2
  have hMN : ∀ i j, |M i j| ≤ M i j := fun i j => (abs_of_nonneg (h.marginM_nonneg i j)).le
  have hNω : ∀ i, (M *ᵥ ω) i ≤ (1 + C₂) * ω i := by
    intro i
    have hterm : ∀ j, M i j * ω j =
        (if i = j then β i else 0) / Real.sqrt (τ i) + K i j * β j / τ j / Real.sqrt (τ i) := by
      intro j
      have hi := h.sqrt_pos i
      simp only [M, hω, marginM_apply, marginH_apply]
      split_ifs with hij
      · subst hij
        rw [h.K_diag, add_zero]
        obtain ⟨a, ha, hτa, hsa⟩ := h.sqrt_eq i
        rw [hsa, hτa]; field_simp; ring
      · obtain ⟨a, ha, hτa, hsa⟩ := h.sqrt_eq j
        rw [hsa, hτa]; field_simp; ring
    have hexp : (M *ᵥ ω) i = (β i + ∑ j, K i j * β j / τ j) / Real.sqrt (τ i) := by
      simp only [mulVec, dotProduct]
      rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_add_distrib, ← Finset.sum_div,
        ← Finset.sum_div, Finset.sum_ite_eq, if_pos (Finset.mem_univ _), add_div]
    rw [hexp, hω]
    simp only
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (by linarith [hrow i]) (h.sqrt_pos i).le
  have hz : ∀ i, |z i| ≤ s * ω i := by
    intro i
    simp only [z, D, invSqrtDiag, mulVec_diagonal, hω, abs_mul,
      abs_inv, abs_of_pos (h.sqrt_pos i)]
    rw [← mul_div_assoc, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (he i) (h.sqrt_pos i).le
  have hCH := abs_inv_mulVec_le h.marginM_isHermitian (by linarith [h.δ_pos] : 0 < δ / 2)
    hlow hup hMN (by linarith : 0 ≤ 1 + C₂) hNω hs hz i
  show |v i| ≤ _
  rw [hvi, abs_div, abs_of_pos (h.sqrt_pos i), div_le_iff₀ (h.sqrt_pos i)]
  calc |(M⁻¹ *ᵥ z) i| ≤ _ := hCH
    _ = marginConst (Fintype.card ι) δ C₂ * s * β i / τ i * Real.sqrt (τ i) := by
        obtain ⟨a, ha, hτa, hsa⟩ := h.sqrt_eq i
        simp only [hω]
        rw [marginConst, hsa, hτa]
        have aux : ∀ X b : ℝ, X * (b / a) = X * b / (a * a) * a := fun X b => by
          field_simp
        exact aux _ _

end MarginHyp

end Margins

end LTFixedRank
