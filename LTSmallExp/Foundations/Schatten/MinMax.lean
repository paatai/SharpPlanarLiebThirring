import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef

/-!
# The min–max principle for Hermitian matrices

Let `H : Matrix n n 𝕜` be Hermitian, with eigenvalues `λ_0 ≥ λ_1 ≥ …` (`eigenvalues₀`) and an
orthonormal basis `(e_i)` of eigenvectors numbered as the eigenvalues (`eigBasis`). In the
coordinates `c_i` of `v` in this basis, `re ⟪v, H v⟫ = Σ_i λ_i |c_i|²` and `‖v‖² = Σ_i |c_i|²`.
Hence `λ_k ‖v‖² ≤ re ⟪v, H v⟫` on `topSpace k = span {e_i : i ≤ k}` (dimension `k + 1`) and
`re ⟪v, H v⟫ ≤ λ_k ‖v‖²` on `botSpace k = span {e_i : k ≤ i}` (dimension `card n - k`). A subspace
of dimension `≥ k + 1` meets `botSpace k` and a subspace of codimension `≤ k` meets `topSpace k`
nontrivially, which gives the Courant–Fischer characterization of `λ_k`.

We state it for `√λ_k` (`sqrtEig`, set to `0` for `k ≥ card n`) of a matrix whose quadratic form
is the square of a given function `N ≥ 0` (`IsSqrtForm`): `N v = ‖A v‖` for `H = AᴴA` gives the
singular values of a matrix `A`, and `N c = ‖Σ_i c_i v_i‖` for the Gram matrix of a family `v`
gives the singular values of the family. Consequences: comparison (`sqrtEig_le_mul_of_le`) and
Weyl's inequality for sums (`sqrtEig_add_le`).
-/

open Matrix Finset Module

noncomputable section

namespace LTSmallExp

namespace MinMax

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n 𝕜}

/-- An orthonormal basis of eigenvectors of `H`, numbered as the eigenvalues `eigenvalues₀`. -/
def eigBasis (hH : H.IsHermitian) :
    OrthonormalBasis (Fin (Fintype.card n)) 𝕜 (EuclideanSpace 𝕜 n) :=
  (isSymmetric_toEuclideanLin_iff.mpr hH).eigenvectorBasis finrank_euclideanSpace

theorem toEuclideanLin_eigBasis (hH : H.IsHermitian) (i : Fin (Fintype.card n)) :
    toEuclideanLin H (eigBasis hH i) = (hH.eigenvalues₀ i : 𝕜) • eigBasis hH i :=
  (isSymmetric_toEuclideanLin_iff.mpr hH).apply_eigenvectorBasis finrank_euclideanSpace i

theorem repr_toEuclideanLin (hH : H.IsHermitian) (v : EuclideanSpace 𝕜 n)
    (i : Fin (Fintype.card n)) :
    (eigBasis hH).repr (toEuclideanLin H v) i = hH.eigenvalues₀ i * (eigBasis hH).repr v i :=
  (isSymmetric_toEuclideanLin_iff.mpr hH).eigenvectorBasis_apply_self_apply finrank_euclideanSpace
    v i

theorem norm_sq_eq_sum (hH : H.IsHermitian) (v : EuclideanSpace 𝕜 n) :
    ‖v‖ ^ 2 = ∑ i, ‖(eigBasis hH).repr v i‖ ^ 2 := by
  rw [← (eigBasis hH).repr.norm_map, EuclideanSpace.norm_sq_eq]

theorem re_inner_eq_sum (hH : H.IsHermitian) (v : EuclideanSpace 𝕜 n) :
    RCLike.re (inner 𝕜 v (toEuclideanLin H v)) =
      ∑ i, hH.eigenvalues₀ i * ‖(eigBasis hH).repr v i‖ ^ 2 := by
  rw [← (eigBasis hH).repr.inner_map_map, PiLp.inner_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [repr_toEuclideanLin]
  simp only [RCLike.inner_apply, RCLike.mul_re, RCLike.mul_im, RCLike.ofReal_re, RCLike.ofReal_im,
    RCLike.conj_re, RCLike.conj_im, RCLike.norm_sq_eq_def]
  ring

/-- The span of the eigenvectors `e_i`, `i ∈ s`. -/
def eigSpan (hH : H.IsHermitian) (s : Set (Fin (Fintype.card n))) :
    Submodule 𝕜 (EuclideanSpace 𝕜 n) :=
  Submodule.span 𝕜 (eigBasis hH '' s)

theorem mem_eigSpan (hH : H.IsHermitian) {s : Set (Fin (Fintype.card n))}
    {v : EuclideanSpace 𝕜 n} : v ∈ eigSpan hH s ↔ ∀ i ∉ s, (eigBasis hH).repr v i = 0 := by
  rw [eigSpan, ← (eigBasis hH).coe_toBasis, (eigBasis hH).toBasis.mem_span_image]
  constructor
  · intro h i hi
    by_contra hne
    exact hi (h (by simpa [OrthonormalBasis.coe_toBasis_repr_apply] using hne))
  · intro h i hi
    by_contra hni
    exact (Finsupp.mem_support_iff.1 hi)
      (by simpa [OrthonormalBasis.coe_toBasis_repr_apply] using h i hni)

theorem finrank_eigSpan (hH : H.IsHermitian) (s : Set (Fin (Fintype.card n))) [Fintype s] :
    finrank 𝕜 (eigSpan hH s) = Fintype.card s := by
  rw [eigSpan, Set.image_eq_range]
  exact finrank_span_eq_card
    ((eigBasis hH).orthonormal.linearIndependent.comp _ Subtype.val_injective)

theorem le_re_inner_of_mem (hH : H.IsHermitian) {s : Set (Fin (Fintype.card n))} {c : ℝ}
    (hc : ∀ i ∈ s, c ≤ hH.eigenvalues₀ i) {v : EuclideanSpace 𝕜 n} (hv : v ∈ eigSpan hH s) :
    c * ‖v‖ ^ 2 ≤ RCLike.re (inner 𝕜 v (toEuclideanLin H v)) := by
  rw [re_inner_eq_sum hH, norm_sq_eq_sum hH, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ s
  · exact mul_le_mul_of_nonneg_right (hc i hi) (sq_nonneg _)
  · simp [(mem_eigSpan hH).1 hv i hi]

theorem re_inner_le_of_mem (hH : H.IsHermitian) {s : Set (Fin (Fintype.card n))} {c : ℝ}
    (hc : ∀ i ∈ s, hH.eigenvalues₀ i ≤ c) {v : EuclideanSpace 𝕜 n} (hv : v ∈ eigSpan hH s) :
    RCLike.re (inner 𝕜 v (toEuclideanLin H v)) ≤ c * ‖v‖ ^ 2 := by
  rw [re_inner_eq_sum hH, norm_sq_eq_sum hH, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ s
  · exact mul_le_mul_of_nonneg_right (hc i hi) (sq_nonneg _)
  · simp [(mem_eigSpan hH).1 hv i hi]

/-- `span {e_i : i ≤ k}`. -/
def topSpace (hH : H.IsHermitian) (k : ℕ) : Submodule 𝕜 (EuclideanSpace 𝕜 n) :=
  eigSpan hH {i | i.val ≤ k}

/-- `span {e_i : k ≤ i}` (zero for `k ≥ card n`). -/
def botSpace (hH : H.IsHermitian) (k : ℕ) : Submodule 𝕜 (EuclideanSpace 𝕜 n) :=
  eigSpan hH {i | k ≤ i.val}

theorem finrank_topSpace (hH : H.IsHermitian) {k : ℕ} (hk : k < Fintype.card n) :
    k + 1 ≤ finrank 𝕜 (topSpace hH k) := by
  rw [topSpace, finrank_eigSpan]
  have e : Fintype.card {i : Fin (Fintype.card n) | i.val ≤ k} =
      Fintype.card {i : Fin (Fintype.card n) // i.val ≤ k} := Fintype.card_congr (Equiv.refl _)
  have h := Fintype.card_le_of_injective
    (fun j : Fin (k + 1) => (⟨⟨j.val, by omega⟩, by simp; omega⟩ :
      {i : Fin (Fintype.card n) // i.val ≤ k}))
    (by
      intro a b hab
      simp only [Subtype.mk.injEq, Fin.mk.injEq] at hab
      exact Fin.ext hab)
  rw [Fintype.card_fin] at h
  omega

theorem finrank_botSpace (hH : H.IsHermitian) (k : ℕ) :
    Fintype.card n ≤ finrank 𝕜 (botSpace hH k) + k := by
  rw [botSpace, finrank_eigSpan]
  have e : Fintype.card {i : Fin (Fintype.card n) | k ≤ i.val} =
      Fintype.card {i : Fin (Fintype.card n) // k ≤ i.val} := Fintype.card_congr (Equiv.refl _)
  have h1 := Fintype.card_subtype_compl (fun i : Fin (Fintype.card n) => k ≤ i.val)
  have h2 := Fintype.card_le_of_injective
    (fun i : {i : Fin (Fintype.card n) // ¬ k ≤ i.val} => (⟨i.1.val, by omega⟩ : Fin k))
    (by
      intro a b hab
      simp only [Fin.mk.injEq] at hab
      exact Subtype.ext (Fin.ext hab))
  have h3 := Fintype.card_subtype_le (fun i : Fin (Fintype.card n) => k ≤ i.val)
  rw [Fintype.card_fin] at h1 h2 h3
  omega

omit [DecidableEq n] in
theorem exists_ne_zero_mem_inf {U V : Submodule 𝕜 (EuclideanSpace 𝕜 n)}
    (h : Fintype.card n < finrank 𝕜 U + finrank 𝕜 V) : ∃ v, v ∈ U ∧ v ∈ V ∧ v ≠ 0 := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq U V
  have h2 : finrank 𝕜 ↥(U ⊔ V) ≤ Fintype.card n :=
    (Submodule.finrank_le _).trans finrank_euclideanSpace.le
  have h3 : U ⊓ V ≠ ⊥ := by
    rw [← Submodule.one_le_finrank_iff]
    omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h3
  exact ⟨v, (Submodule.mem_inf.1 hv).1, (Submodule.mem_inf.1 hv).2, hv0⟩

/-- `N` is a square root of the quadratic form `v ↦ re ⟪v, H v⟫` of the Hermitian matrix `H`.
(The matrix is determined by the proof `hH`, so that it is never restated.) -/
structure IsSqrtForm (_hH : H.IsHermitian) (N : EuclideanSpace 𝕜 n → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ N v
  sq_eq : ∀ v, N v ^ 2 = RCLike.re (inner 𝕜 v (toEuclideanLin H v))

/-- `√λ_k(H)` for `k < card n`, and `0` for `k ≥ card n`. -/
def sqrtEig (hH : H.IsHermitian) (k : ℕ) : ℝ :=
  if h : k < Fintype.card n then Real.sqrt (hH.eigenvalues₀ ⟨k, h⟩) else 0

theorem sqrtEig_nonneg (hH : H.IsHermitian) (k : ℕ) : 0 ≤ sqrtEig hH k := by
  unfold sqrtEig
  split_ifs
  · exact Real.sqrt_nonneg _
  · exact le_rfl

theorem sqrtEig_of_le (hH : H.IsHermitian) {k : ℕ} (hk : Fintype.card n ≤ k) :
    sqrtEig hH k = 0 := by
  unfold sqrtEig
  rw [dite_eq_right (not_lt.2 hk)]

theorem sqrtEig_congr {H' : Matrix n n 𝕜} (hH : H.IsHermitian) (hH' : H'.IsHermitian)
    (h : H = H') : sqrtEig hH = sqrtEig hH' := by
  subst h
  rfl

theorem sqrtEig_antitone (hH : H.IsHermitian) : Antitone (sqrtEig hH) := by
  intro k k' hkk'
  by_cases h' : k' < Fintype.card n
  · have h : k < Fintype.card n := lt_of_le_of_lt hkk' h'
    unfold sqrtEig
    rw [dite_eq_left h, dite_eq_left h']
    exact Real.sqrt_le_sqrt (hH.eigenvalues₀_antitone (Fin.mk_le_mk.2 hkk'))
  · rw [sqrtEig_of_le hH (not_lt.1 h')]
    exact sqrtEig_nonneg hH k

omit [Fintype n] [DecidableEq n] in
/-- The preimage of a subspace has codimension at most that of the subspace. -/
theorem finrank_comap_add {V W : Type*} [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
    [AddCommGroup W] [Module 𝕜 W] [FiniteDimensional 𝕜 W] (f : V →ₗ[𝕜] W)
    (U : Submodule 𝕜 W) :
    finrank 𝕜 U + finrank 𝕜 V ≤ finrank 𝕜 (U.comap f) + finrank 𝕜 W := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (U.mkQ ∘ₗ f)
  rw [LinearMap.ker_comp, Submodule.ker_mkQ] at h1
  have h2 : finrank 𝕜 (LinearMap.range (U.mkQ ∘ₗ f)) ≤ finrank 𝕜 (W ⧸ U) :=
    Submodule.finrank_le _
  have h3 := Submodule.finrank_quotient_add_finrank U
  omega

namespace IsSqrtForm

variable {N : EuclideanSpace 𝕜 n → ℝ} {hH : H.IsHermitian}

theorem map_zero (hN : IsSqrtForm hH N) : N 0 = 0 := by
  have h := hN.sq_eq 0
  simp only [_root_.map_zero, inner_zero_right] at h
  exact pow_eq_zero_iff two_ne_zero |>.1 h

theorem sq_apply_eigBasis (hN : IsSqrtForm hH N) (i : Fin (Fintype.card n)) :
    N (eigBasis hH i) ^ 2 = hH.eigenvalues₀ i := by
  rw [hN.sq_eq, toEuclideanLin_eigBasis, inner_smul_right, inner_self_eq_norm_sq_to_K,
    (eigBasis hH).orthonormal.1 i]
  simp

theorem eigenvalues₀_nonneg (hN : IsSqrtForm hH N) (i : Fin (Fintype.card n)) :
    0 ≤ hH.eigenvalues₀ i := by
  rw [← hN.sq_apply_eigBasis i]
  positivity

theorem sqrtEig_sq (hN : IsSqrtForm hH N) {k : ℕ} (hk : k < Fintype.card n) :
    sqrtEig hH k ^ 2 = hH.eigenvalues₀ ⟨k, hk⟩ := by
  unfold sqrtEig
  rw [dite_eq_left hk, Real.sq_sqrt (hN.eigenvalues₀_nonneg _)]

theorem apply_eigBasis (hN : IsSqrtForm hH N) (i : Fin (Fintype.card n)) :
    N (eigBasis hH i) = sqrtEig hH i := by
  unfold sqrtEig
  rw [dite_eq_left i.2, ← hN.sq_apply_eigBasis i, Real.sqrt_sq (hN.nonneg _)]

theorem sqrtEig_mul_le (hN : IsSqrtForm hH N) {k : ℕ} (hk : k < Fintype.card n)
    {v : EuclideanSpace 𝕜 n} (hv : v ∈ topSpace hH k) : sqrtEig hH k * ‖v‖ ≤ N v := by
  have h := le_re_inner_of_mem hH (c := hH.eigenvalues₀ ⟨k, hk⟩)
    (fun i hi => hH.eigenvalues₀_antitone (show i ≤ ⟨k, hk⟩ from hi)) hv
  rw [← hN.sq_eq, ← hN.sqrtEig_sq hk, ← mul_pow] at h
  exact (pow_le_pow_iff_left₀ (mul_nonneg (sqrtEig_nonneg hH k) (norm_nonneg v)) (hN.nonneg v)
    two_ne_zero).1 h

theorem le_sqrtEig_mul (hN : IsSqrtForm hH N) (k : ℕ) {v : EuclideanSpace 𝕜 n}
    (hv : v ∈ botSpace hH k) : N v ≤ sqrtEig hH k * ‖v‖ := by
  by_cases hk : k < Fintype.card n
  · have h := re_inner_le_of_mem hH (c := hH.eigenvalues₀ ⟨k, hk⟩)
      (fun i hi => hH.eigenvalues₀_antitone (show ⟨k, hk⟩ ≤ i from hi)) hv
    rw [← hN.sq_eq, ← hN.sqrtEig_sq hk, ← mul_pow] at h
    exact (pow_le_pow_iff_left₀ (hN.nonneg v) (mul_nonneg (sqrtEig_nonneg hH k) (norm_nonneg v))
      two_ne_zero).1 h
  · have hv0 : v = 0 := by
      have hv' := (mem_eigSpan hH).1 hv
      rw [← (eigBasis hH).sum_repr v]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hv' i (by simp only [Set.mem_ofPred_eq, not_le]; omega), zero_smul]
    rw [hv0, hN.map_zero, norm_zero, mul_zero]

/-- **Min–max, lower bound**: a subspace of dimension `≥ k + 1` on which `c ‖v‖ ≤ N v` forces
`c ≤ √λ_k`. -/
theorem le_sqrtEig (hN : IsSqrtForm hH N) {k : ℕ} (S : Submodule 𝕜 (EuclideanSpace 𝕜 n))
    (hS : k + 1 ≤ finrank 𝕜 S) {c : ℝ} (hc : ∀ v ∈ S, c * ‖v‖ ≤ N v) : c ≤ sqrtEig hH k := by
  have hSn : finrank 𝕜 S ≤ Fintype.card n :=
    (Submodule.finrank_le S).trans finrank_euclideanSpace.le
  obtain ⟨v, hvS, hvB, hv0⟩ := exists_ne_zero_mem_inf (U := S) (V := botSpace hH k)
    (by have := finrank_botSpace hH k; omega)
  exact le_of_mul_le_mul_right ((hc v hvS).trans (hN.le_sqrtEig_mul k hvB))
    (norm_pos_iff.2 hv0)

/-- **Min–max, upper bound**: a subspace of codimension `≤ k` on which `N v ≤ c ‖v‖` forces
`√λ_k ≤ c`. -/
theorem sqrtEig_le (hN : IsSqrtForm hH N) {k : ℕ} (R : Submodule 𝕜 (EuclideanSpace 𝕜 n))
    (hR : Fintype.card n ≤ finrank 𝕜 R + k) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ v ∈ R, N v ≤ c * ‖v‖) : sqrtEig hH k ≤ c := by
  by_cases hk : k < Fintype.card n
  · obtain ⟨v, hvR, hvT, hv0⟩ := exists_ne_zero_mem_inf (U := R) (V := topSpace hH k)
      (by have := finrank_topSpace hH hk; omega)
    exact le_of_mul_le_mul_right ((hN.sqrtEig_mul_le hk hvT).trans (hc v hvR))
      (norm_pos_iff.2 hv0)
  · rw [sqrtEig_of_le hH (not_lt.1 hk)]
    exact hc0

end IsSqrtForm

/-- **Comparison**: `N₁ ≤ t N₂` pointwise implies `√λ_k(H₁) ≤ t √λ_k(H₂)`. -/
theorem sqrtEig_le_mul_of_le {H₁ H₂ : Matrix n n 𝕜} {hH₁ : H₁.IsHermitian}
    {hH₂ : H₂.IsHermitian} {N₁ N₂ : EuclideanSpace 𝕜 n → ℝ} (hN₁ : IsSqrtForm hH₁ N₁)
    (hN₂ : IsSqrtForm hH₂ N₂) {t : ℝ} (ht : 0 ≤ t) (h : ∀ v, N₁ v ≤ t * N₂ v) (k : ℕ) :
    sqrtEig hH₁ k ≤ t * sqrtEig hH₂ k :=
  hN₁.sqrtEig_le (botSpace hH₂ k) (finrank_botSpace hH₂ k)
    (mul_nonneg ht (sqrtEig_nonneg hH₂ k)) fun v hv =>
      (h v).trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hN₂.le_sqrtEig_mul k hv) ht)

/-- **Weyl's inequality**: `N ≤ N₁ + N₂` pointwise implies
`√λ_{i+j}(H) ≤ √λ_i(H₁) + √λ_j(H₂)`. -/
theorem sqrtEig_add_le {H₁ H₂ : Matrix n n 𝕜} {hH : H.IsHermitian} {hH₁ : H₁.IsHermitian}
    {hH₂ : H₂.IsHermitian} {N N₁ N₂ : EuclideanSpace 𝕜 n → ℝ} (hN : IsSqrtForm hH N)
    (hN₁ : IsSqrtForm hH₁ N₁) (hN₂ : IsSqrtForm hH₂ N₂) (h : ∀ v, N v ≤ N₁ v + N₂ v) (i j : ℕ) :
    sqrtEig hH (i + j) ≤ sqrtEig hH₁ i + sqrtEig hH₂ j := by
  apply hN.sqrtEig_le (botSpace hH₁ i ⊓ botSpace hH₂ j)
  · have h1 := finrank_botSpace hH₁ i
    have h2 := finrank_botSpace hH₂ j
    have h3 := Submodule.finrank_sup_add_finrank_inf_eq (botSpace hH₁ i) (botSpace hH₂ j)
    have h4 : finrank 𝕜 ↥(botSpace hH₁ i ⊔ botSpace hH₂ j) ≤ Fintype.card n :=
      (Submodule.finrank_le _).trans finrank_euclideanSpace.le
    omega
  · exact add_nonneg (sqrtEig_nonneg _ _) (sqrtEig_nonneg _ _)
  · intro v hv
    rw [add_mul]
    exact (h v).trans (add_le_add (hN₁.le_sqrtEig_mul i (Submodule.mem_inf.1 hv).1)
      (hN₂.le_sqrtEig_mul j (Submodule.mem_inf.1 hv).2))

theorem sqrtEig_eq_zero {hH : H.IsHermitian} {N : EuclideanSpace 𝕜 n → ℝ}
    (hN : IsSqrtForm hH N) (h : ∀ v, N v = 0) (k : ℕ) : sqrtEig hH k = 0 :=
  le_antisymm
    (hN.sqrtEig_le ⊤ (by simp [finrank_top, finrank_euclideanSpace]) le_rfl
      (fun v _ => by simp [h v]))
    (sqrtEig_nonneg hH k)

/-- Symmetric functions of the eigenvalues can be computed in any orthonormal basis of
eigenvectors. -/
theorem sum_comp_eigenvalues₀ (hH : H.IsHermitian) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 n)) (d : ι → ℝ)
    (hf : ∀ i, toEuclideanLin H (f i) = (d i : 𝕜) • f i) (g : ℝ → ℝ) :
    ∑ k, g (hH.eigenvalues₀ k) = ∑ i, g (d i) := by
  have hT : (toEuclideanLin H).IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hH
  have h1 : (toEuclideanLin H).charpoly.roots =
      Multiset.map (RCLike.ofReal ∘ d) Finset.univ.val := by
    rw [← LinearMap.charpoly_toMatrix (toEuclideanLin H) f.toBasis]
    have : LinearMap.toMatrix f.toBasis f.toBasis (toEuclideanLin H) =
        diagonal (fun i => (d i : 𝕜)) := by
      ext i j
      rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
        OrthonormalBasis.coe_toBasis_repr_apply, hf, map_smul, f.repr_self, diagonal_apply]
      by_cases hij : i = j
      · subst hij
        simp [RCLike.real_smul_eq_coe_mul]
      · simp [hij]
    rw [this, charpoly_diagonal, Polynomial.roots_prod _ _
      (by simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero])]
    simp
  have h2 := hT.roots_charpoly_eq_eigenvalues finrank_euclideanSpace
  have h3 : Multiset.map ((RCLike.ofReal : ℝ → 𝕜) ∘ hH.eigenvalues₀) Finset.univ.val =
      Multiset.map ((RCLike.ofReal : ℝ → 𝕜) ∘ d) Finset.univ.val := by
    rw [← h1]
    exact h2.symm
  have h4 := congrArg (fun s => (Multiset.map (fun z : 𝕜 => g (RCLike.re z)) s).sum) h3
  simp only [Multiset.map_map] at h4
  rw [Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum]
  convert h4 using 2 <;> simp [Function.comp_def]

end MinMax

end LTSmallExp
