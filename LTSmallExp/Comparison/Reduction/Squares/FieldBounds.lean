import LTSmallExp.Comparison.Reduction.Squares.Woodbury

/-!
# Completing the squares: bounds for fields

Elementary bounds for `H¹` functions at the momentum `k`: the Dirichlet integral over a set is
at most the `k`-norm, the `k`-norm of a sum is at most twice the sum of the `k`-norms, and the
`k`-norm of the field of a source `Σ √P_i h_i` is controlled by a form bound for the `P_i`.
-/

open MeasureTheory Set
open scoped InnerProductSpace

noncomputable section

namespace LTSmallExp.Comparison.Squares

open LTFixedRank (L2 H1 toL2 toL2Fun innerU grad)

theorem innerU_self_nonneg (k : ℝ) (w : H1) : 0 ≤ innerU k w w := by
  rw [LTFixedRank.innerU_self]; positivity

theorem norm_grad_sq_le_innerU (k : ℝ) (w : H1) : ‖grad w‖ ^ 2 ≤ innerU k w w := by
  rw [LTFixedRank.innerU_self]
  exact le_add_of_nonneg_right (by positivity)

theorem norm_toL2_sq_le_innerU {k : ℝ} (hk : 1 / 2 ≤ k) (w : H1) :
    ‖toL2 w‖ ^ 2 ≤ 4 * innerU k w w := by
  rw [LTFixedRank.innerU_self]
  have hk2 : 1 / 4 ≤ k ^ 2 := by nlinarith
  nlinarith [sq_nonneg ‖grad w‖, sq_nonneg ‖toL2 w‖]

theorem norm_sq_le_innerU {k : ℝ} (hk : 1 / 2 ≤ k) (w : H1) : ‖w‖ ^ 2 ≤ 4 * innerU k w w := by
  rw [LTFixedRank.norm_sq_eq, LTFixedRank.innerU_self]
  have hk2 : 1 / 4 ≤ k ^ 2 := by nlinarith
  nlinarith [sq_nonneg ‖grad w‖, sq_nonneg ‖toL2 w‖]

theorem integrable_norm_grad_sq (w : H1) :
    Integrable fun y => ‖(grad w : Plane → Plane) y‖ ^ 2 :=
  (L2.integrable_inner (grad w) (grad w)).congr
    (Filter.Eventually.of_forall fun _ => real_inner_self_eq_norm_sq _)

theorem norm_grad_sq_eq_integral (w : H1) :
    ‖grad w‖ ^ 2 = ∫ y, ‖(grad w : Plane → Plane) y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => real_inner_self_eq_norm_sq _)

theorem setIntegral_norm_grad_sq_nonneg (A : Set Plane) (w : H1) :
    0 ≤ ∫ y in A, ‖(grad w : Plane → Plane) y‖ ^ 2 :=
  integral_nonneg fun _ => by positivity

theorem setIntegral_norm_grad_sq_le (A : Set Plane) (w : H1) :
    ∫ y in A, ‖(grad w : Plane → Plane) y‖ ^ 2 ≤ ‖grad w‖ ^ 2 := by
  rw [norm_grad_sq_eq_integral]
  exact setIntegral_le_integral (integrable_norm_grad_sq w)
    (Filter.Eventually.of_forall fun _ => by positivity)

theorem setIntegral_norm_grad_sq_le_innerU (A : Set Plane) (k : ℝ) (w : H1) :
    ∫ y in A, ‖(grad w : Plane → Plane) y‖ ^ 2 ≤ innerU k w w :=
  (setIntegral_norm_grad_sq_le A w).trans (norm_grad_sq_le_innerU k w)

theorem norm_add_sq_le_two {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h1 : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

theorem norm_sub_sq_le_two {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h1 : ‖x - y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 2
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

theorem setIntegral_grad_add_le (A : Set Plane) (a b : H1) :
    ∫ y in A, ‖(grad (a + b) : Plane → Plane) y‖ ^ 2 ≤
      2 * (∫ y in A, ‖(grad a : Plane → Plane) y‖ ^ 2) +
        2 * ∫ y in A, ‖(grad b : Plane → Plane) y‖ ^ 2 := by
  have hae : (fun y => ‖(grad (a + b) : Plane → Plane) y‖ ^ 2) =ᵐ[volume]
      fun y => ‖(grad a : Plane → Plane) y + (grad b : Plane → Plane) y‖ ^ 2 := by
    rw [map_add]
    filter_upwards [Lp.coeFn_add (grad a) (grad b)] with y hy
    rw [hy, Pi.add_apply]
  have hia := (integrable_norm_grad_sq a).integrableOn (s := A)
  have hib := (integrable_norm_grad_sq b).integrableOn (s := A)
  calc ∫ y in A, ‖(grad (a + b) : Plane → Plane) y‖ ^ 2
      = ∫ y in A, ‖(grad a : Plane → Plane) y + (grad b : Plane → Plane) y‖ ^ 2 :=
        integral_congr_ae (ae_restrict_of_ae hae)
    _ ≤ ∫ y in A, (2 * ‖(grad a : Plane → Plane) y‖ ^ 2 +
          2 * ‖(grad b : Plane → Plane) y‖ ^ 2) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by positivity)
          ((hia.const_mul 2).add (hib.const_mul 2))
          (Filter.Eventually.of_forall fun _ => norm_add_sq_le_two _ _)
    _ = 2 * (∫ y in A, ‖(grad a : Plane → Plane) y‖ ^ 2) +
          2 * ∫ y in A, ‖(grad b : Plane → Plane) y‖ ^ 2 := by
        rw [integral_add (hia.const_mul 2) (hib.const_mul 2), integral_const_mul,
          integral_const_mul]

theorem innerU_add_self_le (k : ℝ) (a b : H1) :
    innerU k (a + b) (a + b) ≤ 2 * innerU k a a + 2 * innerU k b b := by
  have h := innerU_self_nonneg k (a - b)
  simp only [map_add, map_sub, add_apply, sub_apply]
    at h ⊢
  rw [LTFixedRank.innerU_comm k b a] at h ⊢
  linarith

theorem innerU_sub_self_le (k : ℝ) (a b : H1) :
    innerU k (a - b) (a - b) ≤ 2 * innerU k a a + 2 * innerU k b b := by
  have h := innerU_self_nonneg k (a + b)
  simp only [map_add, map_sub, add_apply, sub_apply]
    at h ⊢
  rw [LTFixedRank.innerU_comm k b a] at h ⊢
  linarith

/-- The `k`-norm of the field `W` of a source `Σ_{i ∈ s} √P_i h_i` is at most `B Σ ‖h_i‖²` when
`Σ ∫ P_i φ² ≤ B ‖φ‖_k²` for all `φ ∈ H¹`. -/
theorem innerU_field_le {k : ℝ} {J : Type*} (s : Finset J) (P : J → Plane → ℝ) (h : J → L2)
    (hPm : ∀ i ∈ s, Measurable (P i)) (hP0 : ∀ i ∈ s, ∀ y, 0 ≤ P i y)
    (hPb : ∀ i ∈ s, ∃ B, ∀ y, P i y ≤ B)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ φ : H1, ∑ i ∈ s, ∫ y, P i y * toL2 φ y ^ 2 ≤ B * innerU k φ φ)
    {W : H1} (hW : ∀ v : H1, innerU k W v =
      ⟪∑ i ∈ s, bddMulL2 (fun y => Real.sqrt (P i y)) (h i), toL2 v⟫_ℝ) :
    innerU k W W ≤ B * ∑ i ∈ s, ‖h i‖ ^ 2 := by
  set M : J → L2 := fun i => bddMulL2 (fun y => Real.sqrt (P i y)) (toL2 W) with hM
  set X := innerU k W W with hX
  have hX0 : 0 ≤ X := innerU_self_nonneg k W
  have h1 : X = ∑ i ∈ s, ⟪h i, M i⟫_ℝ := by
    rw [hX, hW W, sum_inner]
    exact Finset.sum_congr rfl fun i hi => inner_mulSqrt_comm (hPm i hi) (hPb i hi) _ _
  have h2 : X ≤ ∑ i ∈ s, ‖h i‖ * ‖M i‖ := by
    rw [h1]
    exact Finset.sum_le_sum fun i _ => real_inner_le_norm _ _
  have h4 : ∑ i ∈ s, ‖M i‖ ^ 2 ≤ B * X := by
    have : ∑ i ∈ s, ‖M i‖ ^ 2 = ∑ i ∈ s, ∫ y, P i y * toL2 W y ^ 2 :=
      Finset.sum_congr rfl fun i hi => norm_mulSqrt_sq (hPm i hi) (hP0 i hi) (hPb i hi) _
    rw [this]
    exact hB W
  have hH0 : 0 ≤ ∑ i ∈ s, ‖h i‖ ^ 2 := Finset.sum_nonneg fun i _ => by positivity
  have h5 : X ^ 2 ≤ (∑ i ∈ s, ‖h i‖ ^ 2) * (B * X) :=
    calc X ^ 2 ≤ (∑ i ∈ s, ‖h i‖ * ‖M i‖) ^ 2 := pow_le_pow_left₀ hX0 h2 2
      _ ≤ (∑ i ∈ s, ‖h i‖ ^ 2) * ∑ i ∈ s, ‖M i‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq s _ _
      _ ≤ (∑ i ∈ s, ‖h i‖ ^ 2) * (B * X) := mul_le_mul_of_nonneg_left h4 hH0
  rcases hX0.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · have h6 : X * X ≤ (B * ∑ i ∈ s, ‖h i‖ ^ 2) * X := by nlinarith
    exact le_of_mul_le_mul_right h6 h0

/-- The single-source case of `innerU_field_le`. -/
theorem innerU_field_le_one {k : ℝ} {P : Plane → ℝ} (h : L2) (hPm : Measurable P)
    (hP0 : ∀ y, 0 ≤ P y) (hPb : ∃ B, ∀ y, P y ≤ B) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ φ : H1, ∫ y, P y * toL2 φ y ^ 2 ≤ B * innerU k φ φ)
    {W : H1} (hW : ∀ v : H1, innerU k W v = ⟪bddMulL2 (fun y => Real.sqrt (P y)) h, toL2 v⟫_ℝ) :
    innerU k W W ≤ B * ‖h‖ ^ 2 := by
  have := innerU_field_le (k := k) (Finset.univ : Finset Unit) (fun _ => P) (fun _ => h)
    (fun _ _ => hPm) (fun _ _ => hP0) (fun _ _ => hPb) hB0 (fun φ => by simpa using hB φ)
    (W := W) (fun v => by simpa using hW v)
  simpa using this

/-- A function of `H¹` whose pairings are those of a source is its field. -/
theorem toL2_eq_of_innerU {k : ℝ} (hk : 0 < k) {s : L2} {V : H1}
    (hV : ∀ v : H1, innerU k V v = ⟪s, toL2 v⟫_ℝ) : toL2 V = LTFixedRank.resolvent 0 k s := by
  obtain ⟨W, hW, hWv⟩ := exists_field hk s
  have h0 : innerU k (V - W) (V - W) = 0 := by
    simp only [map_sub, sub_apply, hV, hWv, sub_self]
  have h1 := LTFixedRank.innerU_self_ge k (V - W)
  rw [h0] at h1
  have hk2 : 0 < min 1 (k ^ 2) := lt_min one_pos (by positivity)
  have h2 : ‖V - W‖ ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg ‖V - W‖]) (sq_nonneg _)
  have h3 : V = W := sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2))
  rw [h3, hW]

/-- The coefficients `e^{−9000l}` sum to at most `2`. -/
theorem summable_exp_nineK : Summable fun l : ℕ => Real.exp (-(9000 * l)) := by
  have e : (fun l : ℕ => Real.exp (-(9000 * l))) = fun l => Real.exp (-9000) ^ l := by
    funext l; rw [← Real.exp_nat_mul]; ring_nf
  rw [e]
  exact summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by norm_num))

theorem tsum_exp_nineK_le : ∑' l : ℕ, Real.exp (-(9000 * l)) ≤ 2 := by
  have e : (fun l : ℕ => Real.exp (-(9000 * l))) = fun l => Real.exp (-9000) ^ l := by
    funext l; rw [← Real.exp_nat_mul]; ring_nf
  have hr : Real.exp (-9000) ≤ 1 / 2 :=
    (Real.exp_le_exp.2 (by norm_num : (-9000 : ℝ) ≤ -1)).trans Real.exp_neg_one_lt_half.le
  rw [e, tsum_geometric_of_lt_one (Real.exp_pos _).le (by linarith)]
  rw [inv_le_comm₀ (by linarith) (by norm_num)]
  linarith

theorem summable_exp_grad (Ω : ℕ → Set Plane) (w : H1) :
    Summable fun l : ℕ =>
      Real.exp (-(9000 * l)) * ∫ y in Ω l, ‖(grad w : Plane → Plane) y‖ ^ 2 :=
  Summable.of_nonneg_of_le
    (fun _ => mul_nonneg (Real.exp_pos _).le (setIntegral_norm_grad_sq_nonneg _ _))
    (fun _ => mul_le_mul_of_nonneg_left (setIntegral_norm_grad_sq_le _ _) (Real.exp_pos _).le)
    (summable_exp_nineK.mul_right _)

theorem setIntegral_le_tsum_exp_grad (Ω : ℕ → Set Plane) (w : H1) :
    ∫ y in Ω 0, ‖(grad w : Plane → Plane) y‖ ^ 2 ≤
      ∑' l : ℕ, Real.exp (-(9000 * l)) * ∫ y in Ω l, ‖(grad w : Plane → Plane) y‖ ^ 2 := by
  have := (summable_exp_grad Ω w).le_tsum 0
    (fun l _ => mul_nonneg (Real.exp_pos _).le (setIntegral_norm_grad_sq_nonneg _ _))
  simpa using this

theorem tsum_exp_grad_add_le (Ω : ℕ → Set Plane) (k : ℝ) (U X : H1) :
    ∑' l : ℕ, Real.exp (-(9000 * l)) * ∫ y in Ω l, ‖(grad (U + X) : Plane → Plane) y‖ ^ 2 ≤
      2 * (∑' l : ℕ, Real.exp (-(9000 * l)) * ∫ y in Ω l, ‖(grad U : Plane → Plane) y‖ ^ 2) +
        4 * innerU k X X := by
  have hX := innerU_self_nonneg k X
  have h1 : ∀ l : ℕ, Real.exp (-(9000 * l)) *
      ∫ y in Ω l, ‖(grad (U + X) : Plane → Plane) y‖ ^ 2 ≤
      2 * (Real.exp (-(9000 * l)) * ∫ y in Ω l, ‖(grad U : Plane → Plane) y‖ ^ 2) +
        2 * innerU k X X * Real.exp (-(9000 * l)) := by
    intro l
    have e1 := setIntegral_grad_add_le (Ω l) U X
    have e2 := setIntegral_norm_grad_sq_le_innerU (Ω l) k X
    have he := (Real.exp_pos (-(9000 * (l : ℝ)))).le
    have e3 := mul_le_mul_of_nonneg_left e1 he
    have e4 := mul_le_mul_of_nonneg_left e2 he
    linarith
  have hs2 := (summable_exp_grad Ω U).mul_left 2
  have hs3 : Summable fun l : ℕ => 2 * innerU k X X * Real.exp (-(9000 * l)) :=
    summable_exp_nineK.mul_left _
  calc ∑' l : ℕ, Real.exp (-(9000 * l)) * ∫ y in Ω l, ‖(grad (U + X) : Plane → Plane) y‖ ^ 2
      ≤ ∑' l : ℕ, (2 * (Real.exp (-(9000 * l)) *
          ∫ y in Ω l, ‖(grad U : Plane → Plane) y‖ ^ 2) +
            2 * innerU k X X * Real.exp (-(9000 * l))) :=
        (summable_exp_grad Ω (U + X)).tsum_le_tsum h1 (hs2.add hs3)
    _ = 2 * (∑' l : ℕ, Real.exp (-(9000 * l)) * ∫ y in Ω l, ‖(grad U : Plane → Plane) y‖ ^ 2) +
          2 * innerU k X X * ∑' l : ℕ, Real.exp (-(9000 * l)) := by
        rw [hs2.tsum_add hs3, tsum_mul_left, tsum_mul_left]
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left tsum_exp_nineK_le (by positivity : 0 ≤ 2 * innerU k X X)
        linarith

/-- The pointwise form of a finite sum in `L²`. -/
theorem coeFn_finset_sum {J : Type*} (s : Finset J) (F : J → L2) :
    ((∑ i ∈ s, F i : L2) : Plane → ℝ) =ᵐ[volume] fun y => ∑ i ∈ s, (F i : Plane → ℝ) y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero _ _ _
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (F a) (∑ i ∈ s, F i), ih] with y h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_insert ha]

end LTSmallExp.Comparison.Squares
