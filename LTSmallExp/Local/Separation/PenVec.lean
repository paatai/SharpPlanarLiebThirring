import LTSmallExp.Local.Separation.Realref
import LTSmallExp.Local.Separation.Cluster.Quadratic

/-!
# The vector of the rank-one penalty (paper, lines 897–905)

For sites `J`, a site `c ∈ J` and `B = M(κ/2)` (marks `σ`) with `B_J ⪰ 0` and `a = B_cc > 0`, let
`b = B e_c / √a` on `J`, extended by zero off `J` (`penVec`). Then

* `b_c = √a` and `b_l = 0` for `l ∉ J`;
* `(b·v)² ≤ v B v` for `v` supported on `J` (Cauchy–Schwarz for the form of `B_J`), that is
  `bbᵗ ⪯ B` on `J`;
* `Σ b_l² ≤ tr B_J`;
* `k ↦ M(k)` is strictly decreasing in the Loewner order (`quad_markMat_strictAnti`: the
  derivative in `log k` is minus the Gram matrix of translates, which is positive definite), so
  `M_J(k) - bbᵗ ≻ 0` and `n₊((M(k) - bbᵗ)_J) = |J|` for `0 < k < κ/2`.
-/

open MeasureTheory Metric Filter Topology Matrix

noncomputable section

namespace LTSmallExp.Local

/-- **Strict Loewner monotonicity**: `k ↦ vᵀ M(k) v` is strictly decreasing for `v ≠ 0`. -/
theorem quad_markMat_strictAnti {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℝ)
    {x : ι → Plane} (hx : Function.Injective x) {v : ι → ℝ} (hv : v ≠ 0) {k k' : ℝ}
    (hk : 0 < k) (hkk : k < k') :
    v ⬝ᵥ (markMat s x k' *ᵥ v) < v ⬝ᵥ (markMat s x k *ᵥ v) := by
  have hquad : ∀ A : Matrix ι ι ℝ, v ⬝ᵥ (A *ᵥ v) = ∑ a, ∑ b, v a * A a b * v b := fun A => by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hG : ∀ θ : ℝ, 0 < v ⬝ᵥ ((Matrix.of fun a b =>
      LTFixedRank.besselPInt (Real.exp θ * ‖x a - x b‖)) *ᵥ v) := by
    intro θ
    set e := (Fintype.equivFin ι).symm
    have hy : Function.Injective fun i => x (e i) := hx.comp e.injective
    have h1 := (LTFixedRank.besselPInt_posDef hy (Real.exp_pos θ)).submatrix e.symm.injective
    have h2 : (Matrix.of fun i j => LTFixedRank.besselPInt
        (Real.exp θ * ‖x (e i) - x (e j)‖)).submatrix e.symm e.symm =
        Matrix.of fun a b => LTFixedRank.besselPInt (Real.exp θ * ‖x a - x b‖) := by
      ext a b; simp
    rw [h2] at h1
    have h3 := h1.dotProduct_mulVec_pos hv
    rwa [star_trivial] at h3
  have hentry : ∀ a b θ, HasDerivAt (fun θ => Trace.markMatrix s x θ a b)
      (-LTFixedRank.besselPInt (Real.exp θ * ‖x a - x b‖)) θ := by
    intro a b θ
    by_cases hab : a = b
    · subst hab
      have e : (fun θ => Trace.markMatrix s x θ a a) = fun θ => s a - θ := by
        funext θ; simp [Trace.markMatrix, Trace.yukawaMatrix]
      rw [e, sub_self, norm_zero, mul_zero, LTFixedRank.besselPInt_zero]
      simpa using (hasDerivAt_id θ).const_sub (s a)
    · have e : (fun θ => Trace.markMatrix s x θ a b) =
          fun θ => LTFixedRank.besselK0 (Real.exp θ * ‖x a - x b‖) := by
        funext θ; simp [Trace.markMatrix, Trace.yukawaMatrix, hab]
      rw [e]
      have hD : 0 < ‖x a - x b‖ := norm_pos_iff.2 (sub_ne_zero.2 (hx.ne hab))
      have hz : 0 < Real.exp θ * ‖x a - x b‖ := mul_pos (Real.exp_pos θ) hD
      have h1 : HasDerivAt (fun θ => Real.exp θ * ‖x a - x b‖) (Real.exp θ * ‖x a - x b‖) θ :=
        (Real.hasDerivAt_exp θ).mul_const _
      have h2 := (LTFixedRank.hasDerivAt_besselK0_P hz).comp θ h1
      rw [← LTFixedRank.besselP_eq_integral hz]
      exact h2.congr_deriv (by field_simp)
  set φ : ℝ → ℝ := fun θ => ∑ a, ∑ b, v a * Trace.markMatrix s x θ a b * v b with hφ
  have hφd : ∀ θ, HasDerivAt φ (-(v ⬝ᵥ ((Matrix.of fun a b =>
      LTFixedRank.besselPInt (Real.exp θ * ‖x a - x b‖)) *ᵥ v))) θ := fun θ => by
    have := HasDerivAt.fun_sum (u := Finset.univ) fun a _ => HasDerivAt.fun_sum
      (u := Finset.univ) fun b _ => ((hentry a b θ).const_mul (v a)).mul_const (v b)
    convert this using 1
    rw [hquad]
    simp only [Matrix.of_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hanti : StrictAnti φ := strictAnti_of_deriv_neg fun θ => by
    rw [(hφd θ).deriv]
    linarith [hG θ]
  have h := hanti (Real.log_lt_log hk hkk)
  show v ⬝ᵥ (Trace.markMatrix s x (Real.log k') *ᵥ v) <
    v ⬝ᵥ (Trace.markMatrix s x (Real.log k) *ᵥ v)
  rw [hquad, hquad]
  exact h

/-- `B_J ⪰ 0` makes the form of `B` nonnegative on the vectors supported on `J`. -/
theorem quad_nonneg_of_support {ι : Type*} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℝ}
    {J : Finset ι} (hpsd : (B.submatrix (Subtype.val : J → ι) Subtype.val).PosSemidef)
    {y : ι → ℝ} (hy : ∀ l, y l ≠ 0 → l ∈ J) : 0 ≤ y ⬝ᵥ (B *ᵥ y) := by
  have hext : Cluster.extend J (fun l : J => y l) = y := by
    funext l
    by_cases hl : l ∈ J
    · simp [Cluster.extend, hl]
    · have : y l = 0 := by
        by_contra h
        exact hl (hy l h)
      simp [Cluster.extend, hl, this]
  have h := hpsd.dotProduct_mulVec_nonneg (fun l : J => y l)
  rw [star_trivial, ← Cluster.quad_extend, hext] at h
  exact h

theorem markMat_symm {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℝ) (x : ι → Plane)
    (k : ℝ) (l l' : ι) : markMat s x k l l' = markMat s x k l' l :=
  (star_trivial _).symm.trans ((markMat_isHermitian s x k).apply l' l)

section PenVec

variable {m : ℕ}

/-- The vector `b = B e_l / √a` of the rank-one penalty, `B = M(κ/2)` on the sites `J` and
`a = B_ll`, extended by zero off `J`. -/
def penVec (g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (J : Finset (Fin m)) (κ : ℝ)
    (l : Fin m) : Fin m → ℝ :=
  fun l' => if l' ∈ J then
    markMat (markAt g b Z x) x (κ / 2) l' l / Real.sqrt (markMat (markAt g b Z x) x (κ / 2) l l)
  else 0

variable {g b : ℝ} {Z : Plane → ℝ} {x : Fin m → Plane} {J : Finset (Fin m)} {κ : ℝ}
  {c : Fin m}

theorem penVec_of_notMem {l : Fin m} (hl : l ∉ J) : penVec g b Z x J κ c l = 0 := by
  simp [penVec, hl]

theorem penVec_self (hc : c ∈ J) (ha : 0 < markMat (markAt g b Z x) x (κ / 2) c c) :
    penVec g b Z x J κ c c = Real.sqrt (markMat (markAt g b Z x) x (κ / 2) c c) := by
  simp only [penVec, hc, ite_true]
  exact Real.div_sqrt

/-- Cauchy–Schwarz for `B_J`: `(b·v)² ≤ vᵀ B v` for `v` supported on `J`. -/
theorem sq_penVec_dotProduct_le (hc : c ∈ J)
    (hpsd : ((markMat (markAt g b Z x) x (κ / 2)).submatrix (Subtype.val : J → Fin m)
      Subtype.val).PosSemidef)
    (ha : 0 < markMat (markAt g b Z x) x (κ / 2) c c) {v : Fin m → ℝ}
    (hv : ∀ l, v l ≠ 0 → l ∈ J) :
    (penVec g b Z x J κ c ⬝ᵥ v) ^ 2 ≤ v ⬝ᵥ (markMat (markAt g b Z x) x (κ / 2) *ᵥ v) := by
  set B := markMat (markAt g b Z x) x (κ / 2) with hB
  have hS : ∀ l l', B l l' = B l' l := markMat_symm _ _ _
  set a := B c c with ha_def
  set w := (B *ᵥ v) c with hw
  have hbv : penVec g b Z x J κ c ⬝ᵥ v = w / Real.sqrt a := by
    simp only [hw, dotProduct, mulVec, penVec, ← hB, ← ha_def, Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : l ∈ J
    · simp only [hl, ↓reduceIte]
      rw [hS l c]
      ring
    · have : v l = 0 := by
        by_contra h
        exact hl (hv l h)
      simp only [hl, ↓reduceIte, this]
      ring
  set y : Fin m → ℝ := v - (w / a) • Pi.single c 1 with hydef
  have hy : ∀ l, y l ≠ 0 → l ∈ J := by
    intro l hl
    by_cases hlc : l = c
    · rw [hlc]
      exact hc
    · apply hv l
      simpa [hydef, Pi.single_apply, hlc] using hl
  have hq := quad_nonneg_of_support hpsd hy
  rw [hydef] at hq
  rw [Cluster.quad_sub_single B hS v c] at hq
  rw [hbv, div_pow, Real.sq_sqrt ha.le]
  have e : 2 * (w / a) * w - (w / a) ^ 2 * a = w ^ 2 / a := by
    field_simp
    ring
  linarith

/-- `Σ b_l² ≤ tr B_J`. -/
theorem sum_penVec_sq_le (hc : c ∈ J)
    (hpsd : ((markMat (markAt g b Z x) x (κ / 2)).submatrix (Subtype.val : J → Fin m)
      Subtype.val).PosSemidef)
    (ha : 0 < markMat (markAt g b Z x) x (κ / 2) c c) :
    ∑ l, penVec g b Z x J κ c l ^ 2 ≤ ∑ l ∈ J, markMat (markAt g b Z x) x (κ / 2) l l := by
  have h1 : ∀ l ∈ J, penVec g b Z x J κ c l ^ 2 ≤ markMat (markAt g b Z x) x (κ / 2) l l := by
    intro l hl
    have h := sq_penVec_dotProduct_le hc hpsd ha (v := Pi.single l 1) fun l' hl' => by
      by_cases h : l' = l
      · rw [h]
        exact hl
      · simp [h] at hl'
    have e1 : penVec g b Z x J κ c ⬝ᵥ Pi.single l 1 = penVec g b Z x J κ c l := by
      rw [dotProduct_single, mul_one]
    have e2 : Pi.single l (1 : ℝ) ⬝ᵥ markMat (markAt g b Z x) x (κ / 2) *ᵥ Pi.single l 1 =
        markMat (markAt g b Z x) x (κ / 2) l l := by
      simp only [dotProduct, Matrix.mulVec, Pi.single_apply, mul_ite, mul_one, mul_zero,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rwa [e1, e2] at h
  calc ∑ l, penVec g b Z x J κ c l ^ 2 = ∑ l ∈ J, penVec g b Z x J κ c l ^ 2 :=
        (Finset.sum_subset (Finset.subset_univ J) fun l _ hl => by
          rw [penVec_of_notMem hl]
          ring).symm
    _ ≤ _ := Finset.sum_le_sum h1

/-- `M_J(k) - bbᵗ ≻ 0` for `0 < k < κ/2`: all `|J|` directions of `(M(k) - bbᵗ)_J` are
positive. -/
theorem subIdx_markMat_sub_penVec (hx : Function.Injective x) (hc : c ∈ J)
    (hpsd : ((markMat (markAt g b Z x) x (κ / 2)).submatrix (Subtype.val : J → Fin m)
      Subtype.val).PosSemidef)
    (ha : 0 < markMat (markAt g b Z x) x (κ / 2) c c) {k : ℝ} (hk : 0 < k) (hkκ : k < κ / 2) :
    subIdx (markMat (markAt g b Z x) x k -
      vecMulVec (penVec g b Z x J κ c) (penVec g b Z x J κ c)) J = J.card := by
  set bv := penVec g b Z x J κ c with hbv
  set X := markMat (markAt g b Z x) x k - vecMulVec bv bv with hX
  have hXh : X.IsHermitian := by
    have h := (posSemidef_vecMulVec_self_star bv).isHermitian
    rw [star_trivial] at h
    exact (markMat_isHermitian _ _ _).sub h
  have hpd : (X.submatrix (Subtype.val : J → Fin m) Subtype.val).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (hXh.submatrix _) fun u hu => ?_
    rw [star_trivial, ← Cluster.quad_extend]
    set y := Cluster.extend J u with hy
    have hy0 : y ≠ 0 := by
      intro h
      apply hu
      funext l
      have := congrFun h l.1
      simpa [hy, Cluster.extend, l.2] using this
    have hysupp : ∀ l, y l ≠ 0 → l ∈ J := by
      intro l hl
      by_contra h
      exact hl (by simp [hy, Cluster.extend, h])
    have h1 := quad_markMat_strictAnti (markAt g b Z x) hx hy0 hk hkκ
    have h2 := sq_penVec_dotProduct_le hc hpsd ha hysupp
    have h3 : y ⬝ᵥ (X *ᵥ y) = y ⬝ᵥ (markMat (markAt g b Z x) x k *ᵥ y) - (bv ⬝ᵥ y) ^ 2 := by
      rw [hX, sub_mulVec, dotProduct_sub, vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul,
        smul_eq_mul, dotProduct_comm y bv]
      ring
    rw [h3]
    linarith
  unfold subIdx posIdx
  rw [Trace.posIndex_eq_card hpd.1, ENat.toNat_natCast]
  have h : (Finset.univ.filter fun i => 0 < hpd.1.eigenvalues i) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ => hpd.eigenvalues_pos i
  rw [h, Finset.card_univ, Fintype.card_coe]

end PenVec

end LTSmallExp.Local
