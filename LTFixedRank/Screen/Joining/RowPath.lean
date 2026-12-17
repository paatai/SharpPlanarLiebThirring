import LTFixedRank.Bessel.Bounds

/-!
# Row bounds `(rowpath)` from the three-point bound `(3g)` (paper, Section 3.2)

Discs `B(x_j, A_j)` at momentum one, with `A_j ≤ |x_i - x_j|` (`i ≠ j`), depths `τ_j ≥ 1` and
`B_j = K(A_j) ≤ τ_j`. For exterior points (`A_j ≤ |y - x_j|` for all `j`):

* `ell_le_of_le`: `ℓ(t) ≤ 2 + K(A)` for `t ≥ A`, from `K(z) ≥ log(1/z) - 1`;
* `rowpath_sum_le`: `∑_{j ≠ i} K_ij b_j(y) / τ_j ≤ C b_i(y)`;
* `poleSum_le`: `∑_i b_i(x) b_i(y) / τ_i ≤ C K(|x - y|)`;
* `besselK0_near_le`: on the ball `B(x_i, r)`, `r ≤ 1`, `r ≤ |x_i - x_j|/4`, `b_j ≤ C K_ij`.

The constants depend only on `#ι` and the constant of `(3g)`.
-/

open Real Metric Finset

noncomputable section

namespace LTFixedRank

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `ℓ(t) ≤ 2 + K(A)` for `0 < A ≤ t`. -/
lemma ell_le_of_le {A t : ℝ} (hA : 0 < A) (hAt : A ≤ t) : ell t ≤ 2 + besselK0 A := by
  have h1 : ell t ≤ ell A := ell_antitoneOn hA (lt_of_lt_of_le hA hAt) hAt
  have h2 := log_inv_sub_one_le_besselK0 hA
  have h3 := besselK0_pos hA
  have h4 := ell_eq A
  have : max 0 (Real.log A⁻¹) ≤ besselK0 A + 1 := max_le (by linarith) (by linarith)
  linarith

/-- The `(3g)` constant, chosen once. -/
def C3g : ℝ := besselK0_mul_besselK0_le.choose

lemma C3g_pos : 0 < C3g := besselK0_mul_besselK0_le.choose_spec.1

lemma three_g {a b d : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hdab : d ≤ a + b) :
    besselK0 a * besselK0 b ≤ C3g * besselK0 d * (ell a + ell b) :=
  besselK0_mul_besselK0_le.choose_spec.2 a b d ha hb hd hdab

/-- One term of the row bound: if `A ≤ a`, `A ≤ b`, `d ≤ a + b`, `K(A) ≤ τ`, `1 ≤ τ`, then
`K(a) K(b) / τ ≤ 6 C₃ K(d)`. -/
lemma besselK0_mul_div_le {A a b d τ : ℝ} (hA : 0 < A) (ha : A ≤ a) (hb : A ≤ b) (hd : 0 < d)
    (hdab : d ≤ a + b) (hτ : 1 ≤ τ) (hBτ : besselK0 A ≤ τ) :
    besselK0 a * besselK0 b / τ ≤ 6 * C3g * besselK0 d := by
  have ha0 : 0 < a := lt_of_lt_of_le hA ha
  have hb0 : 0 < b := lt_of_lt_of_le hA hb
  have h := three_g ha0 hb0 hd hdab
  have hla := ell_le_of_le hA ha
  have hlb := ell_le_of_le hA hb
  have hKd := besselK0_pos hd
  have hC := C3g_pos
  have hKA := besselK0_pos hA
  rw [div_le_iff₀ (by linarith)]
  calc besselK0 a * besselK0 b ≤ C3g * besselK0 d * (ell a + ell b) := h
    _ ≤ C3g * besselK0 d * (2 * (2 + besselK0 A)) := by gcongr; linarith
    _ ≤ C3g * besselK0 d * (6 * τ) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 6 * C3g * besselK0 d * τ := by ring

/-- **`(rowpath)`, first form.** -/
theorem rowpath_sum_le {x₀ : ι → Plane} {A τ : ι → ℝ} (hA : ∀ j, 0 < A j)
    (hsep : ∀ i j, i ≠ j → A j ≤ ‖x₀ i - x₀ j‖) (hτ : ∀ j, 1 ≤ τ j)
    (hBτ : ∀ j, besselK0 (A j) ≤ τ j) {y : Plane} (hy : ∀ j, A j ≤ ‖y - x₀ j‖) (i : ι) :
    ∑ j ∈ univ.erase i, besselK0 ‖x₀ i - x₀ j‖ * besselK0 ‖y - x₀ j‖ / τ j ≤
      6 * C3g * Fintype.card ι * besselK0 ‖y - x₀ i‖ := by
  have hdi : 0 < ‖y - x₀ i‖ := lt_of_lt_of_le (hA i) (hy i)
  calc ∑ j ∈ univ.erase i, besselK0 ‖x₀ i - x₀ j‖ * besselK0 ‖y - x₀ j‖ / τ j
      ≤ ∑ _j ∈ univ.erase i, 6 * C3g * besselK0 ‖y - x₀ i‖ := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        refine besselK0_mul_div_le (hA j) (hsep i j hij) (hy j) hdi ?_ (hτ j) (hBτ j)
        calc ‖y - x₀ i‖ = ‖(x₀ j - x₀ i) + (y - x₀ j)‖ := by congr 1; abel
          _ ≤ ‖x₀ j - x₀ i‖ + ‖y - x₀ j‖ := norm_add_le _ _
          _ = ‖x₀ i - x₀ j‖ + ‖y - x₀ j‖ := by rw [norm_sub_rev]
    _ ≤ ∑ _j : ι, 6 * C3g * besselK0 ‖y - x₀ i‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => by
          have := C3g_pos; have := besselK0_pos hdi; positivity
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

omit [DecidableEq ι] in
/-- **`(rowpath)`, second form**: the pole sum is dominated by the free kernel. -/
theorem poleSum_le_besselK0 {x₀ : ι → Plane} {A τ : ι → ℝ} (hA : ∀ j, 0 < A j)
    (hτ : ∀ j, 1 ≤ τ j) (hBτ : ∀ j, besselK0 (A j) ≤ τ j) {x y : Plane} (hxy : x ≠ y)
    (hx : ∀ j, A j ≤ ‖x - x₀ j‖) (hy : ∀ j, A j ≤ ‖y - x₀ j‖) :
    ∑ i, besselK0 ‖x - x₀ i‖ * besselK0 ‖y - x₀ i‖ / τ i ≤
      6 * C3g * Fintype.card ι * besselK0 ‖x - y‖ := by
  have hd : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  calc ∑ i, besselK0 ‖x - x₀ i‖ * besselK0 ‖y - x₀ i‖ / τ i
      ≤ ∑ _i : ι, 6 * C3g * besselK0 ‖x - y‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine besselK0_mul_div_le (hA i) (hx i) (hy i) hd ?_ (hτ i) (hBτ i)
        calc ‖x - y‖ = ‖(x - x₀ i) - (y - x₀ i)‖ := by congr 1; abel
          _ ≤ ‖x - x₀ i‖ + ‖y - x₀ i‖ := norm_sub_le _ _
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- The constant of `besselK0_sub_le`, chosen once. -/
def CsubK : ℝ := besselK0_sub_le.choose

lemma CsubK_pos : 0 < CsubK := besselK0_sub_le.choose_spec.1

/-- On the ball `B(x_i, r)` with `r ≤ 1` and `4r ≤ |x_i - x_j|`: `b_j(x) ≤ C e K_ij`. -/
theorem besselK0_near_le {xi xj x : Plane} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hr : 4 * r ≤ ‖xi - xj‖) (hxij : xi ≠ xj) (hx : ‖x - xi‖ ≤ r) :
    besselK0 ‖x - xj‖ ≤ CsubK * Real.exp 1 * besselK0 ‖xi - xj‖ := by
  set t := ‖xi - xj‖
  have ht : 0 < t := norm_pos_iff.2 (sub_ne_zero.2 hxij)
  have hlow : t - r ≤ ‖x - xj‖ := by
    have : t ≤ ‖x - xi‖ + ‖x - xj‖ := by
      calc t = ‖(x - xj) - (x - xi)‖ := by simp only [t]; congr 1; abel
        _ ≤ ‖x - xj‖ + ‖x - xi‖ := norm_sub_le _ _
        _ = _ := add_comm _ _
    linarith
  have htr : 0 < t - r := by linarith
  have h1 : besselK0 ‖x - xj‖ ≤ besselK0 (t - r) :=
    besselK0_antitoneOn htr (lt_of_lt_of_le htr hlow) hlow
  have h2 := besselK0_sub_le.choose_spec.2 t r ht hr0 (by linarith)
  have h3 : Real.exp r ≤ Real.exp 1 := Real.exp_le_exp.2 hr1
  have := besselK0_pos ht
  calc besselK0 ‖x - xj‖ ≤ besselK0 (t - r) := h1
    _ ≤ CsubK * Real.exp r * besselK0 t := h2
    _ ≤ CsubK * Real.exp 1 * besselK0 t := by have := CsubK_pos; gcongr

/-- **`(rowpath)` with the interaction matrix** `K_ij = K(|x_i - x_j|)` (`i ≠ j`), `K_ii = 0`. -/
theorem rowpath_sum_ite_le {x₀ : ι → Plane} {A τ : ι → ℝ} (hA : ∀ j, 0 < A j)
    (hsep : ∀ i j, i ≠ j → A j ≤ ‖x₀ i - x₀ j‖) (hτ : ∀ j, 1 ≤ τ j)
    (hBτ : ∀ j, besselK0 (A j) ≤ τ j) {y : Plane} (hy : ∀ j, A j ≤ ‖y - x₀ j‖) (i : ι) :
    ∑ j, (if i = j then 0 else besselK0 ‖x₀ i - x₀ j‖) * besselK0 ‖y - x₀ j‖ / τ j ≤
      6 * C3g * Fintype.card ι * besselK0 ‖y - x₀ i‖ := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), if_pos rfl, zero_mul, zero_div, zero_add]
  refine le_of_eq_of_le ?_ (rowpath_sum_le hA hsep hτ hBτ hy i)
  exact Finset.sum_congr rfl fun j hj => by rw [if_neg (Finset.ne_of_mem_erase hj).symm]

end LTFixedRank
