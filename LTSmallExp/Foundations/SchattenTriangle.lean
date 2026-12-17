import LTSmallExp.Foundations.Schatten

/-!
# The triangle inequality for Schatten norms

`‖A + B‖_{𝔖_p} ≤ ‖A‖_{𝔖_p} + ‖B‖_{𝔖_p}` for `p ≥ 1` (`schattenNorm_add_le`), with constant `1`,
in contrast to the quasi-triangle inequality `schattenPow_add_le`.

The proof goes through **Ky Fan's inequality**
`Σ_{j<k} σ_j(A+B) ≤ Σ_{j<k} σ_j(A) + Σ_{j<k} σ_j(B)` (`sum_singularValue_add_le`).
* Let `(e_j)` be the right singular vectors of `A` (the eigenbasis of `AᴴA`). Then
  `A e_j = σ_j f_j`, where `(f_j)` is orthonormal on `{σ_j ≠ 0}` and `f_j = 0` otherwise
  (`leftVec`). For orthonormal families `(u_i)`, `(v_i)` with at most `k` members, expanding `v_i`
  in `(e_j)` gives `Σ_i re ⟪u_i, A v_i⟫ ≤ Σ_j σ_j d_j` with
  `d_j = ½ Σ_i (|⟪e_j, v_i⟫|² + |⟪u_i, f_j⟫|²)`. By Bessel's inequality `0 ≤ d_j ≤ 1` and
  `Σ_j d_j ≤ k`, so `Σ_j σ_j d_j ≤ Σ_{j<k} σ_j` because `σ` is decreasing (`sum_re_inner_le`).
* For `A + B`, the families `u_i = f_i`, `v_i = e_i` (`i < k`, `σ_i ≠ 0`) give equality, and the
  bound applies to `A` and to `B` separately.

With the decreasing weights `w_j = σ_j(A+B)^{p-1}`, summation by parts turns Ky Fan's inequality
into `Σ_j σ_j(A+B)^p ≤ Σ_j w_j σ_j(A) + Σ_j w_j σ_j(B)`, and Hölder's inequality bounds the right
side by `‖A+B‖_{𝔖_p}^{p-1} (‖A‖_{𝔖_p} + ‖B‖_{𝔖_p})` (`rpow_sum_le_of_partial`).
-/

open Matrix Finset

noncomputable section

namespace LTSmallExp

variable {𝕜 : Type*} [RCLike 𝕜] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

namespace SchattenTriangle

/-! ### Scalar inequalities -/

/-- If `σ` is decreasing and nonnegative, `0 ≤ d_j ≤ 1` and `Σ_{j<N} d_j ≤ k`, then
`Σ_{j<N} σ_j d_j ≤ Σ_{j<k} σ_j`. -/
theorem sum_mul_le_sum_range {σ d : ℕ → ℝ} (hσ : Antitone σ) (hσ0 : ∀ j, 0 ≤ σ j) {N k : ℕ}
    (hd0 : ∀ j ∈ range N, 0 ≤ d j) (hd1 : ∀ j ∈ range N, d j ≤ 1)
    (hdk : ∑ j ∈ range N, d j ≤ k) : ∑ j ∈ range N, σ j * d j ≤ ∑ j ∈ range k, σ j := by
  rcases le_or_gt N k with hNk | hkN
  · calc ∑ j ∈ range N, σ j * d j ≤ ∑ j ∈ range N, σ j :=
          sum_le_sum fun j hj => mul_le_of_le_one_right (hσ0 j) (hd1 j hj)
      _ ≤ ∑ j ∈ range k, σ j :=
          sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hNk) fun j _ _ => hσ0 j
  · have h1 : ∀ j ∈ range N, (σ j - σ k) * d j ≤ if j < k then σ j - σ k else 0 := by
      intro j hj
      split_ifs with hjk
      · exact mul_le_of_le_one_right (sub_nonneg.2 (hσ hjk.le)) (hd1 j hj)
      · have h := hσ (not_lt.1 hjk)
        have h' := hd0 j hj
        nlinarith
    have h2 : ∑ j ∈ range N, (if j < k then σ j - σ k else 0) = ∑ j ∈ range k, (σ j - σ k) := by
      rw [← sum_filter]
      congr 1
      ext j
      simp only [mem_filter, mem_range]
      exact ⟨fun h => h.2, fun h => ⟨h.trans hkN, h⟩⟩
    have h3 : ∑ j ∈ range N, σ j * d j =
        ∑ j ∈ range N, (σ j - σ k) * d j + σ k * ∑ j ∈ range N, d j := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    have h4 : ∑ j ∈ range k, (σ j - σ k) = ∑ j ∈ range k, σ j - k * σ k := by
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    rw [h3]
    calc ∑ j ∈ range N, (σ j - σ k) * d j + σ k * ∑ j ∈ range N, d j
        ≤ ∑ j ∈ range k, (σ j - σ k) + σ k * k :=
          add_le_add ((sum_le_sum h1).trans h2.le) (mul_le_mul_of_nonneg_left hdk (hσ0 k))
      _ = ∑ j ∈ range k, σ j := by rw [h4]; ring

/-- Summation by parts: if `w` is decreasing and nonnegative and all partial sums of `z` are
nonnegative, then `Σ_{j<N} w_j z_j ≥ 0`. -/
theorem sum_mul_nonneg_of_partial {w z : ℕ → ℝ} (hw : Antitone w) (hw0 : ∀ j, 0 ≤ w j)
    (hz : ∀ k, 0 ≤ ∑ j ∈ range k, z j) (N : ℕ) : 0 ≤ ∑ j ∈ range N, w j * z j := by
  have key : ∀ N, ∑ j ∈ range N, w j * z j = w N * ∑ j ∈ range N, z j +
      ∑ i ∈ range N, (w i - w (i + 1)) * ∑ j ∈ range (i + 1), z j := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have e1 : ∑ j ∈ range (N + 1), w j * z j = ∑ j ∈ range N, w j * z j + w N * z N :=
        sum_range_succ _ _
      have e2 : ∑ j ∈ range (N + 1), z j = ∑ j ∈ range N, z j + z N := sum_range_succ _ _
      have e3 : ∑ i ∈ range (N + 1), (w i - w (i + 1)) * ∑ j ∈ range (i + 1), z j =
          ∑ i ∈ range N, (w i - w (i + 1)) * ∑ j ∈ range (i + 1), z j +
            (w N - w (N + 1)) * ∑ j ∈ range (N + 1), z j :=
        sum_range_succ (fun i => (w i - w (i + 1)) * ∑ j ∈ range (i + 1), z j) N
      rw [e1, ih, e3, e2]
      ring
  rw [key]
  exact add_nonneg (mul_nonneg (hw0 N) (hz N))
    (sum_nonneg fun i _ => mul_nonneg (sub_nonneg.2 (hw (Nat.le_succ i))) (hz (i + 1)))

/-- **Weak majorization and `ℓ^p` norms**: if `x` is decreasing and nonnegative and
`Σ_{j<k} x_j ≤ Σ_{j<k} a_j + Σ_{j<k} b_j` for all `k`, then
`(Σ_{j<N} x_j^p)^{1/p} ≤ (Σ_{j<N} a_j^p)^{1/p} + (Σ_{j<N} b_j^p)^{1/p}` for `p ≥ 1`. -/
theorem rpow_sum_le_of_partial {p : ℝ} (hp : 1 ≤ p) {x a b : ℕ → ℝ} (hx : Antitone x)
    (hx0 : ∀ j, 0 ≤ x j) (ha0 : ∀ j, 0 ≤ a j) (hb0 : ∀ j, 0 ≤ b j)
    (hpart : ∀ k, ∑ j ∈ range k, x j ≤ ∑ j ∈ range k, a j + ∑ j ∈ range k, b j) (N : ℕ) :
    (∑ j ∈ range N, x j ^ p) ^ (1 / p) ≤
      (∑ j ∈ range N, a j ^ p) ^ (1 / p) + (∑ j ∈ range N, b j ^ p) ^ (1 / p) := by
  have hw0 : ∀ j, 0 ≤ x j ^ (p - 1) := fun j => Real.rpow_nonneg (hx0 j) _
  have hwa : Antitone fun j => x j ^ (p - 1) := fun i j hij =>
    Real.rpow_le_rpow (hx0 j) (hx hij) (sub_nonneg.2 hp)
  have hxp : ∀ j, x j ^ p = x j ^ (p - 1) * x j := fun j => by
    conv_lhs => rw [show p = (p - 1) + 1 by ring]
    rw [Real.rpow_add' (hx0 j) (by linarith), Real.rpow_one]
  have hmain : ∑ j ∈ range N, x j ^ p ≤
      ∑ j ∈ range N, x j ^ (p - 1) * a j + ∑ j ∈ range N, x j ^ (p - 1) * b j := by
    have h := sum_mul_nonneg_of_partial hwa hw0 (z := fun j => a j + b j - x j)
      (fun k => by
        show 0 ≤ ∑ j ∈ range k, (a j + b j - x j)
        rw [sum_sub_distrib, sum_add_distrib]
        linarith [hpart k]) N
    have e : ∑ j ∈ range N, x j ^ (p - 1) * (a j + b j - x j) =
        ∑ j ∈ range N, x j ^ (p - 1) * a j + ∑ j ∈ range N, x j ^ (p - 1) * b j -
          ∑ j ∈ range N, x j ^ p := by
      rw [← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by rw [hxp]; ring
    have h' : 0 ≤ ∑ j ∈ range N, x j ^ (p - 1) * (a j + b j - x j) := h
    linarith
  have hA0 : 0 ≤ (∑ j ∈ range N, a j ^ p) ^ (1 / p) :=
    Real.rpow_nonneg (sum_nonneg fun j _ => Real.rpow_nonneg (ha0 j) _) _
  have hB0 : 0 ≤ (∑ j ∈ range N, b j ^ p) ^ (1 / p) :=
    Real.rpow_nonneg (sum_nonneg fun j _ => Real.rpow_nonneg (hb0 j) _) _
  rcases hp.eq_or_lt with rfl | hp1
  · simp only [sub_self, Real.rpow_zero, one_mul, Real.rpow_one, div_one] at hmain ⊢
    exact hmain
  have hp0 : p - 1 ≠ 0 := by linarith
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent hp1
  have hwq : ∀ j, (x j ^ (p - 1)) ^ (p / (p - 1)) = x j ^ p := fun j => by
    rw [← Real.rpow_mul (hx0 j)]
    congr 1
    field_simp
  have hHol : ∀ c : ℕ → ℝ, (∀ j, 0 ≤ c j) → ∑ j ∈ range N, x j ^ (p - 1) * c j ≤
      (∑ j ∈ range N, c j ^ p) ^ (1 / p) * (∑ j ∈ range N, x j ^ p) ^ (1 / (p / (p - 1))) := by
    intro c hc
    have h := Real.inner_le_Lp_mul_Lq_of_nonneg (s := range N) hpq (f := c)
      (g := fun j => x j ^ (p - 1)) (fun j _ => hc j) (fun j _ => hw0 j)
    simp only [hwq] at h
    calc ∑ j ∈ range N, x j ^ (p - 1) * c j = ∑ j ∈ range N, c j * x j ^ (p - 1) :=
          sum_congr rfl fun j _ => mul_comm _ _
      _ ≤ _ := h
  set S := ∑ j ∈ range N, x j ^ p with hS
  have hS0 : 0 ≤ S := sum_nonneg fun j _ => Real.rpow_nonneg (hx0 j) _
  have h1 : S ≤ ((∑ j ∈ range N, a j ^ p) ^ (1 / p) + (∑ j ∈ range N, b j ^ p) ^ (1 / p)) *
      S ^ (1 / (p / (p - 1))) := by
    rw [add_mul]
    exact hmain.trans (add_le_add (hHol a ha0) (hHol b hb0))
  have hpq' : 1 / p + 1 / (p / (p - 1)) = 1 := by
    field_simp
    ring
  rcases hS0.eq_or_lt with hS0' | hSpos
  · rw [← hS0', Real.zero_rpow (by positivity)]
    exact add_nonneg hA0 hB0
  · have hsplit : S ^ (1 / p) * S ^ (1 / (p / (p - 1))) = S := by
      rw [← Real.rpow_add hSpos, hpq', Real.rpow_one]
    have hSq : 0 < S ^ (1 / (p / (p - 1))) := Real.rpow_pos_of_pos hSpos _
    have h2 : S ^ (1 / p) * S ^ (1 / (p / (p - 1))) ≤
        ((∑ j ∈ range N, a j ^ p) ^ (1 / p) + (∑ j ∈ range N, b j ^ p) ^ (1 / p)) *
          S ^ (1 / (p / (p - 1))) := by
      rw [hsplit]
      exact h1
    exact le_of_mul_le_mul_right h2 hSq

/-! ### Singular vectors -/

/-- The right singular vectors of `A`: the eigenbasis of `AᴴA`, numbered as the singular
values. -/
def rightVec (A : Matrix m n 𝕜) :
    OrthonormalBasis (Fin (Fintype.card n)) 𝕜 (EuclideanSpace 𝕜 n) :=
  MinMax.eigBasis (isHermitian_conjTranspose_mul_self A)

/-- The left singular vectors `f_j = σ_j⁻¹ A e_j` (`f_j = 0` if `σ_j = 0`). -/
def leftVec (A : Matrix m n 𝕜) (j : Fin (Fintype.card n)) : EuclideanSpace 𝕜 m :=
  ((singularValue A j : 𝕜))⁻¹ • toEuclideanLin A (rightVec A j)

theorem norm_apply_rightVec (A : Matrix m n 𝕜) (j : Fin (Fintype.card n)) :
    ‖toEuclideanLin A (rightVec A j)‖ = singularValue A j := by
  rw [singularValue_eq_sqrtEig]
  exact (isSqrtForm_conjTranspose_mul_self A).apply_eigBasis j

/-- `⟪A e_i, A e_j⟫ = ⟪e_i, AᴴA e_j⟫ = σ_j² δ_ij`. -/
theorem inner_apply_rightVec (A : Matrix m n 𝕜) (i j : Fin (Fintype.card n)) :
    inner 𝕜 (toEuclideanLin A (rightVec A i)) (toEuclideanLin A (rightVec A j)) =
      if i = j then (singularValue A i : 𝕜) ^ 2 else 0 := by
  classical
  have h1 : inner 𝕜 (toEuclideanLin A (rightVec A i)) (toEuclideanLin A (rightVec A j)) =
      inner 𝕜 (rightVec A i) (toEuclideanLin (Aᴴ * A) (rightVec A j)) := by
    rw [toEuclideanLin_mul_apply, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.adjoint_inner_right]
  rw [h1, rightVec, MinMax.toEuclideanLin_eigBasis, inner_smul_right,
    orthonormal_iff_ite.1 (MinMax.eigBasis _).orthonormal]
  split_ifs with hij
  · subst hij
    rw [mul_one, singularValue_fin, ← RCLike.ofReal_pow,
      Real.sq_sqrt (eigenvalues₀_conjTranspose_mul_self_nonneg A _)]
  · rw [mul_zero]

theorem apply_rightVec (A : Matrix m n 𝕜) (j : Fin (Fintype.card n)) :
    toEuclideanLin A (rightVec A j) = (singularValue A j : 𝕜) • leftVec A j := by
  rw [leftVec, smul_smul]
  by_cases h : singularValue A j = 0
  · have h0 : toEuclideanLin A (rightVec A j) = 0 := by
      rw [← norm_eq_zero, norm_apply_rightVec, h]
    rw [h0, smul_zero]
  · rw [mul_inv_cancel₀ (RCLike.ofReal_ne_zero.2 h), one_smul]

theorem leftVec_eq_zero (A : Matrix m n 𝕜) {j : Fin (Fintype.card n)}
    (h : singularValue A j = 0) : leftVec A j = 0 := by
  rw [leftVec, h, RCLike.ofReal_zero, _root_.inv_zero, zero_smul]

theorem inner_leftVec (A : Matrix m n 𝕜) (i j : Fin (Fintype.card n)) :
    inner 𝕜 (leftVec A i) (leftVec A j) = if i = j ∧ singularValue A i ≠ 0 then 1 else 0 := by
  rw [leftVec, leftVec, inner_smul_left, inner_smul_right, inner_apply_rightVec]
  by_cases hij : i = j
  · subst hij
    by_cases h : singularValue A i = 0
    · simp [h]
    · have h' : (singularValue A i : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 h
      simp only [ne_eq, h, not_false_eq_true, and_self, ↓reduceIte, map_inv₀,
        RCLike.conj_ofReal]
      field_simp
  · simp [hij]

/-- The left singular vectors with `σ_j ≠ 0` are orthonormal. -/
theorem orthonormal_leftVec (A : Matrix m n 𝕜) :
    Orthonormal 𝕜 fun j : {j : Fin (Fintype.card n) // singularValue A j ≠ 0} =>
      leftVec A j := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_leftVec]
  by_cases hij : i = j
  · subst hij
    simp [i.2]
  · have h' : (i : Fin (Fintype.card n)) ≠ j := fun h => hij (Subtype.ext h)
    simp [hij, h']

theorem norm_leftVec_le (A : Matrix m n 𝕜) (j : Fin (Fintype.card n)) : ‖leftVec A j‖ ≤ 1 := by
  by_cases h : singularValue A j = 0
  · rw [leftVec_eq_zero A h, norm_zero]
    exact zero_le_one
  · exact ((orthonormal_leftVec A).1 ⟨j, h⟩).le

/-- Bessel's inequality for the left singular vectors. -/
theorem sum_norm_inner_leftVec_le (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 m) :
    ∑ j, ‖inner 𝕜 (leftVec A j) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  classical
  rw [← Fintype.sum_subtype_add_sum_subtype (fun j : Fin (Fintype.card n) => singularValue A j ≠ 0)]
  have h0 : ∑ j : {j : Fin (Fintype.card n) // ¬singularValue A j ≠ 0},
      ‖inner 𝕜 (leftVec A j) x‖ ^ 2 = 0 :=
    sum_eq_zero fun j _ => by
      rw [leftVec_eq_zero A (not_not.1 j.2), inner_zero_left, norm_zero]
      norm_num
  rw [h0, add_zero]
  exact (orthonormal_leftVec A).sum_inner_products_le (x := x)

/-! ### Ky Fan's inequality -/

/-- For orthonormal families `(u_i)`, `(v_i)` with at most `k` members,
`Σ_i re ⟪u_i, A v_i⟫ ≤ Σ_{j<k} σ_j(A)`. -/
theorem sum_re_inner_le {ι : Type*} [Fintype ι] (A : Matrix m n 𝕜)
    {u : ι → EuclideanSpace 𝕜 m} {v : ι → EuclideanSpace 𝕜 n} (hu : Orthonormal 𝕜 u)
    (hv : Orthonormal 𝕜 v) {k : ℕ} (hk : Fintype.card ι ≤ k) :
    ∑ i, RCLike.re (inner 𝕜 (u i) (toEuclideanLin A (v i))) ≤
      ∑ j ∈ range k, singularValue A j := by
  let d : Fin (Fintype.card n) → ℝ := fun j =>
    (∑ i, ‖inner 𝕜 (rightVec A j) (v i)‖ ^ 2 + ∑ i, ‖inner 𝕜 (u i) (leftVec A j)‖ ^ 2) / 2
  have hexp : ∀ i, inner 𝕜 (u i) (toEuclideanLin A (v i)) =
      ∑ j : Fin (Fintype.card n), inner 𝕜 (rightVec A j) (v i) *
        ((singularValue A j : 𝕜) * inner 𝕜 (u i) (leftVec A j)) := by
    intro i
    conv_lhs => rw [← (rightVec A).sum_repr' (v i)]
    simp only [map_sum, map_smul, apply_rightVec, inner_sum, inner_smul_right]
  have hterm : ∀ i, RCLike.re (inner 𝕜 (u i) (toEuclideanLin A (v i))) ≤
      ∑ j : Fin (Fintype.card n), singularValue A j *
        ((‖inner 𝕜 (rightVec A j) (v i)‖ ^ 2 + ‖inner 𝕜 (u i) (leftVec A j)‖ ^ 2) / 2) := by
    intro i
    rw [hexp i]
    refine (RCLike.re_le_norm _).trans ((norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_))
    rw [norm_mul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (singularValue_nonneg _ _)]
    have h2 := two_mul_le_add_sq ‖inner 𝕜 (rightVec A j) (v i)‖ ‖inner 𝕜 (u i) (leftVec A j)‖
    have hσ := singularValue_nonneg A j
    nlinarith [mul_le_mul_of_nonneg_left h2 hσ]
  have hsum : ∑ i, RCLike.re (inner 𝕜 (u i) (toEuclideanLin A (v i))) ≤
      ∑ j : Fin (Fintype.card n), singularValue A j * d j := by
    refine (sum_le_sum fun i _ => hterm i).trans (le_of_eq ?_)
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    simp only [d]
    rw [← mul_sum, ← sum_div, sum_add_distrib]
  have hd0 : ∀ j, 0 ≤ d j := fun j => by positivity
  have hd1 : ∀ j, d j ≤ 1 := by
    intro j
    have h1 : ∑ i, ‖inner 𝕜 (rightVec A j) (v i)‖ ^ 2 ≤ 1 := by
      have h := hv.sum_inner_products_le (x := rightVec A j) (s := univ)
      rw [(rightVec A).orthonormal.1 j, one_pow] at h
      calc ∑ i, ‖inner 𝕜 (rightVec A j) (v i)‖ ^ 2 = ∑ i, ‖inner 𝕜 (v i) (rightVec A j)‖ ^ 2 :=
            sum_congr rfl fun i _ => by rw [norm_inner_symm]
        _ ≤ 1 := h
    have h2 : ∑ i, ‖inner 𝕜 (u i) (leftVec A j)‖ ^ 2 ≤ 1 :=
      (hu.sum_inner_products_le (x := leftVec A j) (s := univ)).trans
        (pow_le_one₀ (norm_nonneg _) (norm_leftVec_le A j))
    show (_ + _) / 2 ≤ 1
    linarith
  have hdk : ∑ j, d j ≤ Fintype.card ι := by
    have h1 : ∑ j, ∑ i, ‖inner 𝕜 (rightVec A j) (v i)‖ ^ 2 = Fintype.card ι := by
      rw [sum_comm]
      simp [(rightVec A).sum_sq_norm_inner_right, hv.1]
    have h2 : ∑ j, ∑ i, ‖inner 𝕜 (u i) (leftVec A j)‖ ^ 2 ≤ Fintype.card ι := by
      rw [sum_comm]
      calc ∑ i, ∑ j, ‖inner 𝕜 (u i) (leftVec A j)‖ ^ 2
          = ∑ i, ∑ j, ‖inner 𝕜 (leftVec A j) (u i)‖ ^ 2 :=
            sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [norm_inner_symm]
        _ ≤ ∑ i, ‖u i‖ ^ 2 := sum_le_sum fun i _ => sum_norm_inner_leftVec_le A (u i)
        _ = Fintype.card ι := by simp [hu.1]
    have h3 : ∑ j, d j = (∑ j, ∑ i, ‖inner 𝕜 (rightVec A j) (v i)‖ ^ 2 +
        ∑ j, ∑ i, ‖inner 𝕜 (u i) (leftVec A j)‖ ^ 2) / 2 := by
      simp only [d]
      rw [← sum_div, sum_add_distrib]
    rw [h3]
    linarith
  let d' : ℕ → ℝ := fun j => if h : j < Fintype.card n then d ⟨j, h⟩ else 0
  have hd'j : ∀ j : Fin (Fintype.card n), d' j = d j := fun j => by
    simp only [d', dite_eq_left j.2]
  have hconv : ∑ j : Fin (Fintype.card n), singularValue A j * d j =
      ∑ j ∈ range (Fintype.card n), singularValue A j * d' j := by
    rw [Finset.sum_range]
    exact sum_congr rfl fun j _ => by rw [hd'j]
  have hdk' : ∑ j ∈ range (Fintype.card n), d' j ≤ k := by
    rw [Finset.sum_range]
    calc ∑ j : Fin (Fintype.card n), d' j = ∑ j, d j := sum_congr rfl fun j _ => hd'j j
      _ ≤ Fintype.card ι := hdk
      _ ≤ k := by exact_mod_cast hk
  have hd0' : ∀ j ∈ range (Fintype.card n), 0 ≤ d' j := fun j _ => by
    simp only [d']
    split_ifs
    · exact hd0 _
    · exact le_rfl
  have hd1' : ∀ j ∈ range (Fintype.card n), d' j ≤ 1 := fun j _ => by
    simp only [d']
    split_ifs
    · exact hd1 _
    · exact zero_le_one
  calc ∑ i, RCLike.re (inner 𝕜 (u i) (toEuclideanLin A (v i)))
        ≤ ∑ j : Fin (Fintype.card n), singularValue A j * d j := hsum
    _ = ∑ j ∈ range (Fintype.card n), singularValue A j * d' j := hconv
    _ ≤ ∑ j ∈ range k, singularValue A j :=
        sum_mul_le_sum_range (singularValue_antitone A) (singularValue_nonneg A) hd0' hd1' hdk'

/-- **Ky Fan's inequality**: `Σ_{j<k} σ_j(A+B) ≤ Σ_{j<k} σ_j(A) + Σ_{j<k} σ_j(B)`. -/
theorem sum_singularValue_add_le (A B : Matrix m n 𝕜) (k : ℕ) :
    ∑ j ∈ range k, singularValue (A + B) j ≤
      ∑ j ∈ range k, singularValue A j + ∑ j ∈ range k, singularValue B j := by
  classical
  let ι := {j : Fin (Fintype.card n) // (j : ℕ) < k ∧ singularValue (A + B) j ≠ 0}
  let u : ι → EuclideanSpace 𝕜 m := fun j => leftVec (A + B) j.1
  let v : ι → EuclideanSpace 𝕜 n := fun j => rightVec (A + B) j.1
  have hu : Orthonormal 𝕜 u :=
    (orthonormal_leftVec (A + B)).comp (fun j : ι => ⟨j.1, j.2.2⟩) fun i j h => by
      simp only [Subtype.mk.injEq] at h
      exact Subtype.ext h
  have hv : Orthonormal 𝕜 v :=
    (rightVec (A + B)).orthonormal.comp (fun j : ι => j.1) Subtype.val_injective
  have hk : Fintype.card ι ≤ k := by
    have h := Fintype.card_le_of_injective (fun j : ι => (⟨j.1, j.2.1⟩ : Fin k)) fun i j h => by
      simp only [Fin.mk.injEq] at h
      exact Subtype.ext (Fin.ext h)
    simpa using h
  have hdiag : ∀ j : ι, RCLike.re (inner 𝕜 (u j) (toEuclideanLin (A + B) (v j))) =
      singularValue (A + B) j.1 := by
    intro j
    simp only [u, v]
    rw [apply_rightVec, inner_smul_right, inner_leftVec, ite_eq_left ⟨rfl, j.2.2⟩, mul_one,
      RCLike.ofReal_re]
  have hsplit : ∀ j : ι, RCLike.re (inner 𝕜 (u j) (toEuclideanLin (A + B) (v j))) =
      RCLike.re (inner 𝕜 (u j) (toEuclideanLin A (v j))) +
        RCLike.re (inner 𝕜 (u j) (toEuclideanLin B (v j))) := by
    intro j
    rw [map_add, LinearMap.add_apply, inner_add_right, map_add]
  have hsum : ∑ j ∈ range k, singularValue (A + B) j = ∑ j : ι, singularValue (A + B) j.1 := by
    symm
    refine sum_bij_ne_zero (fun j _ _ => (j.1 : ℕ)) (fun j _ _ => mem_range.2 j.2.1)
      (fun i _ _ j _ _ h => Subtype.ext (Fin.ext h)) (fun b hb hb0 => ?_) (fun j _ _ => rfl)
    have hbn : b < Fintype.card n := by
      by_contra h
      exact hb0 (singularValue_of_le _ (not_lt.1 h))
    exact ⟨⟨⟨b, hbn⟩, mem_range.1 hb, hb0⟩, mem_univ _, hb0, rfl⟩
  calc ∑ j ∈ range k, singularValue (A + B) j
      = ∑ j : ι, RCLike.re (inner 𝕜 (u j) (toEuclideanLin (A + B) (v j))) := by
        rw [hsum]
        exact sum_congr rfl fun j _ => (hdiag j).symm
    _ = ∑ j : ι, RCLike.re (inner 𝕜 (u j) (toEuclideanLin A (v j))) +
          ∑ j : ι, RCLike.re (inner 𝕜 (u j) (toEuclideanLin B (v j))) := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun j _ => hsplit j
    _ ≤ _ := add_le_add (sum_re_inner_le A hu hv hk) (sum_re_inner_le B hu hv hk)

end SchattenTriangle

/-- **Triangle inequality** for Schatten norms: `‖A + B‖_{𝔖_p} ≤ ‖A‖_{𝔖_p} + ‖B‖_{𝔖_p}` for
`p ≥ 1`. -/
theorem schattenNorm_add_le {p : ℝ} (hp : 1 ≤ p) (A B : Matrix m n 𝕜) :
    schattenNorm p (A + B) ≤ schattenNorm p A + schattenNorm p B :=
  SchattenTriangle.rpow_sum_le_of_partial hp (singularValue_antitone _) (singularValue_nonneg _)
    (singularValue_nonneg _) (singularValue_nonneg _)
    (SchattenTriangle.sum_singularValue_add_le A B) _

end LTSmallExp
