import Mathlib.Analysis.MeanInequalities

/-!
# Scalar inequalities for decreasing sequences

The Schatten-norm inequalities reduce, through Weyl's inequalities, to inequalities for
nonnegative decreasing sequences `F` dominated along subsequences: `F (j + j) ≤ a j b j`,
`F (j + j + j) ≤ a j b j c j`, `F (j + j) ≤ a j + b j`, or `F (Σ_l i_l) ≤ Σ_l G_l (i_l)`.
Each index `j` is hit by at most `M` values of `k` under `k ↦ ⌊k / M⌋`
(`sum_range_comp_div_le`), after which Hölder's inequality applies.
-/

open Finset

noncomputable section

namespace LTSmallExp

namespace Scalar

/-- `Σ_{k < N} g(⌊k/M⌋) ≤ M Σ_{j < N} g(j)` for nonnegative `g`. -/
theorem sum_range_comp_div_le (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k) {M : ℕ} (hM : 0 < M) (N : ℕ) :
    ∑ k ∈ range N, g (k / M) ≤ M * ∑ j ∈ range N, g j := by
  have h1 : ∀ L, ∑ k ∈ range (M * L), g (k / M) = M * ∑ j ∈ range L, g j := by
    intro L
    induction L with
    | zero => simp
    | succ L ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
      congr 1
      have : ∀ x ∈ range M, g ((M * L + x) / M) = g L := by
        intro x hx
        rw [Finset.mem_range] at hx
        congr 1
        rw [Nat.add_comm, Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt hx, zero_add]
      rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc ∑ k ∈ range N, g (k / M) ≤ ∑ k ∈ range (M * N), g (k / M) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.2 (Nat.le_mul_of_pos_left N hM)) (fun _ _ _ => hg _)
    _ = M * ∑ j ∈ range N, g j := h1 N

/-- Weighted power mean: `(Σ x_i)^p ≤ Σ w_i^{1-p} x_i^p` for positive weights with `Σ w_i ≤ 1`. -/
theorem rpow_sum_le_sum_mul_rpow {ι : Type*} (s : Finset ι) {p : ℝ} (hp : 1 ≤ p) (w x : ι → ℝ)
    (hw : ∀ i, 0 < w i) (hx : ∀ i, 0 ≤ x i) (hsw : ∑ i ∈ s, w i ≤ 1) :
    (∑ i ∈ s, x i) ^ p ≤ ∑ i ∈ s, w i ^ (1 - p) * x i ^ p := by
  have hp0 : 0 < p := by linarith
  have key := Real.inner_le_weight_mul_Lp_of_nonneg s hp w (fun i => x i / w i)
    (fun i => (hw i).le) (fun i => div_nonneg (hx i) (hw i).le)
  have e1 : ∀ i, w i * (x i / w i) = x i := fun i => mul_div_cancel₀ _ (hw i).ne'
  have e2 : ∀ i, w i * (x i / w i) ^ p = w i ^ (1 - p) * x i ^ p := by
    intro i
    rw [Real.div_rpow (hx i) (hw i).le, Real.rpow_sub (hw i), Real.rpow_one]
    field_simp
  simp only [e1, e2] at key
  have hS : 0 ≤ ∑ i ∈ s, w i ^ (1 - p) * x i ^ p :=
    sum_nonneg fun i _ => mul_nonneg (Real.rpow_nonneg (hw i).le _) (Real.rpow_nonneg (hx i) _)
  have hW : (∑ i ∈ s, w i) ^ (1 - p⁻¹) ≤ 1 :=
    Real.rpow_le_one (sum_nonneg fun i _ => (hw i).le) hsw
      (by rw [sub_nonneg]; exact inv_le_one_of_one_le₀ hp)
  have key2 : ∑ i ∈ s, x i ≤ (∑ i ∈ s, w i ^ (1 - p) * x i ^ p) ^ p⁻¹ :=
    key.trans (by
      calc (∑ i ∈ s, w i) ^ (1 - p⁻¹) * (∑ i ∈ s, w i ^ (1 - p) * x i ^ p) ^ p⁻¹
          ≤ 1 * (∑ i ∈ s, w i ^ (1 - p) * x i ^ p) ^ p⁻¹ :=
            mul_le_mul_of_nonneg_right hW (Real.rpow_nonneg hS _)
        _ = _ := one_mul _)
  calc (∑ i ∈ s, x i) ^ p ≤ ((∑ i ∈ s, w i ^ (1 - p) * x i ^ p) ^ p⁻¹) ^ p :=
        Real.rpow_le_rpow (sum_nonneg fun i _ => hx i) key2 hp0.le
    _ = _ := Real.rpow_inv_rpow hS hp0.ne'

/-- `(a + b)^p ≤ 2^{p-1} (a^p + b^p)` for `a, b ≥ 0`, `p ≥ 1`. -/
theorem add_rpow_le {p : ℝ} (hp : 1 ≤ p) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ p ≤ 2 ^ (p - 1) * (a ^ p + b ^ p) := by
  have h := rpow_sum_le_sum_mul_rpow (Finset.univ : Finset (Fin 2)) hp (fun _ => 1 / 2) ![a, b]
    (fun _ => by norm_num) (fun i => by fin_cases i <;> simp [ha, hb])
    (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have e : (1 / 2 : ℝ) ^ (1 - p) = 2 ^ (p - 1) := by
    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_sub]
  rw [e, ← mul_add] at h
  exact h

/-- If `F` is nonnegative, decreasing and `F (j + j) ≤ C a_j b_j`, then
`Σ_{k<N} F_k^r ≤ 2 C^r (Σ_{j<N} a_j^p)^{r/p} (Σ_{j<N} b_j^q)^{r/q}` for `1/r = 1/p + 1/q`. -/
theorem sum_rpow_le_of_mul {p q r : ℝ} (hpqr : p.HolderTriple q r) {F a b : ℕ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hF0 : ∀ k, 0 ≤ F k) (hFa : Antitone F) (ha : ∀ j, 0 ≤ a j)
    (hb : ∀ j, 0 ≤ b j) (hF : ∀ j, F (j + j) ≤ C * (a j * b j)) (N : ℕ) :
    ∑ k ∈ range N, F k ^ r ≤
      2 * C ^ r * (∑ j ∈ range N, a j ^ p) ^ (r / p) * (∑ j ∈ range N, b j ^ q) ^ (r / q) := by
  have hr := hpqr.pos'
  have h1 : ∀ k, F k ^ r ≤ C ^ r * (a (k / 2) * b (k / 2)) ^ r := by
    intro k
    rw [← Real.mul_rpow hC (mul_nonneg (ha _) (hb _))]
    exact Real.rpow_le_rpow (hF0 k) ((hFa (show k / 2 + k / 2 ≤ k by omega)).trans (hF _)) hr.le
  have h2 := sum_range_comp_div_le (fun j => (a j * b j) ^ r)
    (fun j => Real.rpow_nonneg (mul_nonneg (ha j) (hb j)) r) two_pos N
  have h3 := Real.Lr_rpow_le_Lp_mul_Lq_of_nonneg (range N) hpqr (fun j _ => ha j)
    (fun j _ => hb j)
  calc ∑ k ∈ range N, F k ^ r ≤ ∑ k ∈ range N, C ^ r * (a (k / 2) * b (k / 2)) ^ r :=
        sum_le_sum fun k _ => h1 k
    _ = C ^ r * ∑ k ∈ range N, (a (k / 2) * b (k / 2)) ^ r := by rw [mul_sum]
    _ ≤ C ^ r * (2 * ∑ j ∈ range N, (a j * b j) ^ r) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast h2) (Real.rpow_nonneg hC r)
    _ ≤ C ^ r * (2 * ((∑ j ∈ range N, a j ^ p) ^ (r / p) *
          (∑ j ∈ range N, b j ^ q) ^ (r / q))) := by gcongr
    _ = _ := by ring

/-- If `F` is nonnegative, decreasing and `F (j + j + j) ≤ a_j b_j c_j`, then
`Σ_{k<N} F_k ≤ 3 (Σ a_j^3)^{1/3} (Σ b_j^3)^{1/3} (Σ c_j^3)^{1/3}`. -/
theorem sum_le_of_mul_mul {F a b c : ℕ → ℝ} (hFa : Antitone F)
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) (hc : ∀ j, 0 ≤ c j)
    (hF : ∀ j, F (j + j + j) ≤ a j * b j * c j) (N : ℕ) :
    ∑ k ∈ range N, F k ≤ 3 * (∑ j ∈ range N, a j ^ (3 : ℝ)) ^ (1 / 3 : ℝ) *
      (∑ j ∈ range N, b j ^ (3 : ℝ)) ^ (1 / 3 : ℝ) *
      (∑ j ∈ range N, c j ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by
  have h1 : ∀ k, F k ≤ a (k / 3) * b (k / 3) * c (k / 3) := fun k =>
    (hFa (show k / 3 + k / 3 + k / 3 ≤ k by omega)).trans (hF _)
  have h2 := sum_range_comp_div_le (fun j => a j * b j * c j)
    (fun j => mul_nonneg (mul_nonneg (ha j) (hb j)) (hc j)) (by norm_num : 0 < 3) N
  set A := ∑ j ∈ range N, a j ^ (3 : ℝ)
  set B := ∑ j ∈ range N, b j ^ (3 : ℝ)
  set C := ∑ j ∈ range N, c j ^ (3 : ℝ)
  have hA : 0 ≤ A := sum_nonneg fun j _ => Real.rpow_nonneg (ha j) _
  have hB : 0 ≤ B := sum_nonneg fun j _ => Real.rpow_nonneg (hb j) _
  have hAB : ∑ j ∈ range N, (a j * b j) ^ (3 / 2 : ℝ) ≤ A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) := by
    have := Real.Lr_rpow_le_Lp_mul_Lq_of_nonneg (range N) (p := 3) (q := 3) (r := 3 / 2)
      ⟨by norm_num, by norm_num, by norm_num⟩ (fun j _ => ha j) (fun j _ => hb j)
    convert this using 3 <;> norm_num
  have hABC : ∑ j ∈ range N, a j * b j * c j ≤
      (∑ j ∈ range N, (a j * b j) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) * C ^ (1 / 3 : ℝ) := by
    have := Real.inner_le_Lp_mul_Lq_of_nonneg (range N) (p := 3 / 2) (q := 3)
      ⟨by norm_num, by norm_num, by norm_num⟩ (f := fun j => a j * b j) (g := c)
      (fun j _ => mul_nonneg (ha j) (hb j)) (fun j _ => hc j)
    convert this using 3
    norm_num
  have hAB' : (∑ j ∈ range N, (a j * b j) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) ≤
      A ^ (1 / 3 : ℝ) * B ^ (1 / 3 : ℝ) := by
    calc (∑ j ∈ range N, (a j * b j) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ)
        ≤ (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) ^ (2 / 3 : ℝ) :=
          Real.rpow_le_rpow (sum_nonneg fun j _ => Real.rpow_nonneg
            (mul_nonneg (ha j) (hb j)) _) hAB (by norm_num)
      _ = A ^ (1 / 3 : ℝ) * B ^ (1 / 3 : ℝ) := by
          rw [Real.mul_rpow (Real.rpow_nonneg hA _) (Real.rpow_nonneg hB _),
            ← Real.rpow_mul hA, ← Real.rpow_mul hB]
          norm_num
  calc ∑ k ∈ range N, F k ≤ ∑ k ∈ range N, a (k / 3) * b (k / 3) * c (k / 3) :=
        sum_le_sum fun k _ => h1 k
    _ ≤ 3 * ∑ j ∈ range N, a j * b j * c j := by exact_mod_cast h2
    _ ≤ 3 * ((∑ j ∈ range N, (a j * b j) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) * C ^ (1 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left hABC (by norm_num)
    _ ≤ 3 * (A ^ (1 / 3 : ℝ) * B ^ (1 / 3 : ℝ) * C ^ (1 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hAB'
          (Real.rpow_nonneg (sum_nonneg fun j _ => Real.rpow_nonneg (hc j) _) _)) (by norm_num)
    _ = _ := by ring

/-- If `F` is nonnegative, decreasing and `F (j + j) ≤ a_j + b_j`, then
`Σ_{k<N} F_k^p ≤ 2^p (Σ_{j<N} a_j^p + Σ_{j<N} b_j^p)` for `p ≥ 1`. -/
theorem sum_rpow_le_of_add {p : ℝ} (hp : 1 ≤ p) {F a b : ℕ → ℝ} (hF0 : ∀ k, 0 ≤ F k)
    (hFa : Antitone F) (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j)
    (hF : ∀ j, F (j + j) ≤ a j + b j) (N : ℕ) :
    ∑ k ∈ range N, F k ^ p ≤ 2 ^ p * (∑ j ∈ range N, a j ^ p + ∑ j ∈ range N, b j ^ p) := by
  have hp0 : 0 < p := by linarith
  have h1 : ∀ k, F k ^ p ≤ (a (k / 2) + b (k / 2)) ^ p := fun k =>
    Real.rpow_le_rpow (hF0 k) ((hFa (show k / 2 + k / 2 ≤ k by omega)).trans (hF _)) hp0.le
  have h2 := sum_range_comp_div_le (fun j => (a j + b j) ^ p)
    (fun j => Real.rpow_nonneg (add_nonneg (ha j) (hb j)) p) two_pos N
  have h22 : (2 : ℝ) * 2 ^ (p - 1) = 2 ^ p := by
    rw [Real.rpow_sub_one (by norm_num)]
    field_simp
  calc ∑ k ∈ range N, F k ^ p ≤ ∑ k ∈ range N, (a (k / 2) + b (k / 2)) ^ p :=
        sum_le_sum fun k _ => h1 k
    _ ≤ 2 * ∑ j ∈ range N, (a j + b j) ^ p := by exact_mod_cast h2
    _ ≤ 2 * ∑ j ∈ range N, 2 ^ (p - 1) * (a j ^ p + b j ^ p) := by
        gcongr with j
        exact add_rpow_le hp (ha j) (hb j)
    _ = 2 ^ p * (∑ j ∈ range N, a j ^ p + ∑ j ∈ range N, b j ^ p) := by
        rw [← mul_sum, ← mul_assoc, h22, sum_add_distrib]

/-- If `F` is nonnegative, decreasing and `F (Σ_{l ∈ s} i_l) ≤ Σ_{l ∈ s} G_l(i_l)` for all
choices of indices, then `Σ_{k<N} F_k^p ≤ 2^{p+1} Σ_{l ∈ s} (l+1)^{2p+2} Σ_{k<N} G_l(k)^p`
for `p ≥ 1` (take `i_l = ⌊k/((l+1)(l+2))⌋`, whose sum is at most `k`). -/
theorem sum_rpow_le_of_sum {p : ℝ} (hp : 1 ≤ p) (s : Finset ℕ) {F : ℕ → ℝ} {G : ℕ → ℕ → ℝ}
    (hF0 : ∀ k, 0 ≤ F k) (hFa : Antitone F) (hG0 : ∀ l k, 0 ≤ G l k)
    (hFG : ∀ i : ℕ → ℕ, F (∑ l ∈ s, i l) ≤ ∑ l ∈ s, G l (i l)) (N : ℕ) :
    ∑ k ∈ range N, F k ^ p ≤
      2 ^ (p + 1) * ∑ l ∈ s, ((l : ℝ) + 1) ^ (2 * p + 2) * ∑ k ∈ range N, G l k ^ p := by
  have hp0 : 0 < p := by linarith
  let M : ℕ → ℕ := fun l => (l + 1) * (l + 2)
  have hMpos : ∀ l, 0 < M l := fun l => by positivity
  have hMcast : ∀ l, (M l : ℝ) = ((l : ℝ) + 1) * ((l : ℝ) + 2) := fun l => by
    simp only [M]
    push_cast
    ring
  have hw : ∑ l ∈ s, 1 / (M l : ℝ) ≤ 1 := by
    obtain ⟨L, hL⟩ : ∃ L, s ⊆ range L :=
      ⟨s.sup id + 1, fun l hl => mem_range.2 (Nat.lt_succ_of_le (le_sup (f := id) hl))⟩
    have htel : ∀ L, ∑ l ∈ range L, 1 / (M l : ℝ) = 1 - 1 / ((L : ℝ) + 1) := by
      intro L
      induction L with
      | zero => simp
      | succ L ih =>
        rw [sum_range_succ, ih, hMcast]
        push_cast
        field_simp
        ring
    calc ∑ l ∈ s, 1 / (M l : ℝ) ≤ ∑ l ∈ range L, 1 / (M l : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hL (fun l _ _ => by positivity)
      _ = 1 - 1 / ((L : ℝ) + 1) := htel L
      _ ≤ 1 := by
          have : 0 ≤ 1 / ((L : ℝ) + 1) := by positivity
          linarith
  have hidx : ∀ k, ∑ l ∈ s, k / M l ≤ k := by
    intro k
    have : ((∑ l ∈ s, k / M l : ℕ) : ℝ) ≤ k := by
      push_cast
      calc ∑ l ∈ s, ((k / M l : ℕ) : ℝ) ≤ ∑ l ∈ s, (k : ℝ) * (1 / (M l : ℝ)) :=
            sum_le_sum fun l _ => by rw [mul_one_div]; exact Nat.cast_div_le
        _ = k * ∑ l ∈ s, 1 / (M l : ℝ) := by rw [mul_sum]
        _ ≤ k * 1 := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg k)
        _ = k := mul_one _
    exact_mod_cast this
  have h1 : ∀ k, F k ^ p ≤ ∑ l ∈ s, (M l : ℝ) ^ (p - 1) * G l (k / M l) ^ p := by
    intro k
    have hF' : F k ≤ ∑ l ∈ s, G l (k / M l) := (hFa (hidx k)).trans (hFG fun l => k / M l)
    have hw' := rpow_sum_le_sum_mul_rpow s hp (fun l => 1 / (M l : ℝ)) (fun l => G l (k / M l))
      (fun l => by have := hMpos l; positivity) (fun l => hG0 _ _) hw
    calc F k ^ p ≤ (∑ l ∈ s, G l (k / M l)) ^ p := Real.rpow_le_rpow (hF0 k) hF' hp0.le
      _ ≤ ∑ l ∈ s, (1 / (M l : ℝ)) ^ (1 - p) * G l (k / M l) ^ p := hw'
      _ = _ := by
        refine sum_congr rfl fun l _ => ?_
        have := hMpos l
        rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_sub]
  have h2 : ∀ l, ∑ k ∈ range N, G l (k / M l) ^ p ≤ M l * ∑ j ∈ range N, G l j ^ p := fun l =>
    sum_range_comp_div_le (fun j => G l j ^ p) (fun j => Real.rpow_nonneg (hG0 l j) p)
      (hMpos l) N
  have h3 : ∀ l, (M l : ℝ) ^ (p - 1) * (M l : ℝ) = (M l : ℝ) ^ p := by
    intro l
    have := hMpos l
    rw [Real.rpow_sub_one (by positivity)]
    field_simp
  have h4 : ∀ l : ℕ, (M l : ℝ) ^ p ≤ 2 ^ (p + 1) * ((l : ℝ) + 1) ^ (2 * p + 2) := by
    intro l
    have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    have hl : (1 : ℝ) ≤ (l : ℝ) + 1 := by linarith
    calc (M l : ℝ) ^ p ≤ (2 * ((l : ℝ) + 1) ^ (2 : ℝ)) ^ p := by
          apply Real.rpow_le_rpow (by positivity) _ hp0.le
          rw [hMcast, Real.rpow_two]
          nlinarith
      _ = 2 ^ p * ((l : ℝ) + 1) ^ (2 * p) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by positivity)]
      _ ≤ 2 ^ (p + 1) * ((l : ℝ) + 1) ^ (2 * p + 2) :=
          mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
            (Real.rpow_le_rpow_of_exponent_le hl (by linarith)) (by positivity) (by positivity)
  calc ∑ k ∈ range N, F k ^ p
      ≤ ∑ k ∈ range N, ∑ l ∈ s, (M l : ℝ) ^ (p - 1) * G l (k / M l) ^ p :=
        sum_le_sum fun k _ => h1 k
    _ = ∑ l ∈ s, (M l : ℝ) ^ (p - 1) * ∑ k ∈ range N, G l (k / M l) ^ p := by
        rw [sum_comm]
        simp_rw [mul_sum]
    _ ≤ ∑ l ∈ s, (M l : ℝ) ^ (p - 1) * ((M l : ℝ) * ∑ j ∈ range N, G l j ^ p) := by
        refine sum_le_sum fun l _ => ?_
        exact mul_le_mul_of_nonneg_left (h2 l) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = ∑ l ∈ s, (M l : ℝ) ^ p * ∑ j ∈ range N, G l j ^ p := by
        refine sum_congr rfl fun l _ => ?_
        rw [← mul_assoc, h3]
    _ ≤ ∑ l ∈ s, 2 ^ (p + 1) * ((l : ℝ) + 1) ^ (2 * p + 2) * ∑ j ∈ range N, G l j ^ p := by
        refine sum_le_sum fun l _ => ?_
        exact mul_le_mul_of_nonneg_right (h4 l)
          (sum_nonneg fun j _ => Real.rpow_nonneg (hG0 l j) p)
    _ = _ := by
        rw [mul_sum]
        simp_rw [mul_assoc]

end Scalar

end LTSmallExp
