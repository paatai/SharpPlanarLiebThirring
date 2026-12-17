import LTFixedRank.Screen.Repulsive.Resolvent
import LTSmallExp.Comparison.TraceExp.ElimOps
import LTFixedRank.Screen.Component

/-!
# Fields of sources and the Schur complement of the fast restriction

(paper, lines 1531–1536.) For `k > 0` the real resolvent `G_k = (−Δ + k²)⁻¹ =
LTFixedRank.resolvent 0 k` is represented through `H¹`: `G_k h = w` with `⟪w, v⟫_k = ⟪h, v⟫` for
all `v ∈ H¹` (`exists_field`). Hence `G_k` is symmetric and nonnegative, and the Gram matrix
`Γ = g⁻¹ + (⟪μ_j, G_k μ_l⟫)` is invertible for `g > 0`.

* `schur_eq`: the Schur complement `⟪s, G s⟫ − aᵀΓ⁻¹a`, `a_j = ⟪μ_j, G s⟫`, equals
  `2⟪s, w⟫ − ‖w‖_k² − g Σ_j ⟪μ_j, w⟫²` at the field `w` of `s − Σ_j (Γ⁻¹a)_j μ_j` (Woodbury, line
  1535).
* `two_inner_mulSqrt_sub_le`, `two_inner_mulSqrt_sub_le_of_orth`: completing the square for a
  source `√P h` against a field `w`: `2⟪√P h, w⟫ − ‖h‖² ≤ ∫ P w²`, and `≤ ∫ P (w − c)²` for every
  constant `c` if `h ⊥ √P`.
* `two_inner_sub_innerU`: `2⟪s, w⟫ − ‖w‖_k² = ⟪s, G s⟫ − ‖V − w‖_k²` for the field `V` of `s`.
-/

open MeasureTheory Matrix
open scoped InnerProductSpace

noncomputable section

namespace LTSmallExp.Comparison.Squares

open LTFixedRank (L2 H1 toL2 toL2Fun innerU resolvent)

/-! ### The field of a source -/

section Field

variable {k : ℝ}

/-- The `H¹` field of a source: `G_k h = w` with `⟪w, v⟫_k = ⟪h, v⟫` for all `v ∈ H¹`. -/
theorem exists_field (hk : 0 < k) (h : L2) :
    ∃ w : H1, toL2 w = resolvent 0 k h ∧ ∀ v : H1, innerU k w v = ⟪h, toL2 v⟫_ℝ := by
  obtain ⟨w, hw, hv⟩ := LTFixedRank.resolvent_spec (γ := 1) one_pos MemLp.zero measurable_zero
    (fun _ => le_rfl) hk (LTFixedRank.Repulsive.noEigenAt_zero hk) h
  refine ⟨w, hw, fun v => ?_⟩
  have := hv v
  rwa [LTFixedRank.Repulsive.formV_zero, sub_zero] at this

/-- `G_k` is symmetric. -/
theorem inner_resolvent_comm (hk : 0 < k) (h₁ h₂ : L2) :
    ⟪h₁, resolvent 0 k h₂⟫_ℝ = ⟪resolvent 0 k h₁, h₂⟫_ℝ := by
  obtain ⟨w₁, hw₁, hv₁⟩ := exists_field hk h₁
  obtain ⟨w₂, hw₂, hv₂⟩ := exists_field hk h₂
  rw [← hw₁, ← hw₂, ← hv₁ w₂, real_inner_comm, ← hv₂ w₁, LTFixedRank.innerU_comm]

/-- `⟪h, G_k h⟫ = ‖w‖_k²` for the field `w` of `h`. -/
theorem inner_resolvent_self {h : L2} {w : H1} (hw : toL2 w = resolvent 0 k h)
    (hv : ∀ v : H1, innerU k w v = ⟪h, toL2 v⟫_ℝ) :
    ⟪h, resolvent 0 k h⟫_ℝ = innerU k w w := by
  rw [← hw, hv]

/-- `G_k` is nonnegative. -/
theorem inner_resolvent_self_nonneg (hk : 0 < k) (h : L2) : 0 ≤ ⟪h, resolvent 0 k h⟫_ℝ := by
  obtain ⟨w, hw, hv⟩ := exists_field hk h
  rw [inner_resolvent_self hw hv, LTFixedRank.innerU_self]
  positivity

/-- `2⟪s, w⟫ − ‖w‖_k² = ⟪s, G_k s⟫ − ‖V − w‖_k²` for the field `V` of `s`. -/
theorem two_inner_sub_innerU {s : L2} {V : H1} (hV : toL2 V = resolvent 0 k s)
    (hv : ∀ v : H1, innerU k V v = ⟪s, toL2 v⟫_ℝ) (w : H1) :
    2 * ⟪s, toL2 w⟫_ℝ - innerU k w w = ⟪s, resolvent 0 k s⟫_ℝ - innerU k (V - w) (V - w) := by
  have h1 : innerU k (V - w) (V - w) =
      innerU k V V - 2 * innerU k V w + innerU k w w := by
    simp only [map_sub, sub_apply, LTFixedRank.innerU_comm k w V]
    ring
  rw [h1, inner_resolvent_self hV hv, hv w]
  ring

end Field

/-! ### The Gram matrix and the Schur complement -/

section Schur

variable {J : Type*} [Fintype J] [DecidableEq J] {k g : ℝ}

/-- The Gram matrix `Γ = g⁻¹ + (⟪μ_j, G_k μ_l⟫)`. -/
def gram (k g : ℝ) (μ : J → L2) : Matrix J J ℝ :=
  g⁻¹ • (1 : Matrix J J ℝ) + Matrix.of fun j l => ⟪μ j, resolvent 0 k (μ l)⟫_ℝ

theorem gram_mulVec_apply (μ : J → L2) (v : J → ℝ) (j : J) :
    (gram k g μ *ᵥ v) j = g⁻¹ * v j + ∑ l, ⟪μ j, resolvent 0 k (μ l)⟫_ℝ * v l := by
  rw [gram, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.of_apply]

theorem dotProduct_gram_mulVec (μ : J → L2) (v : J → ℝ) :
    v ⬝ᵥ (gram k g μ *ᵥ v) =
      g⁻¹ * ∑ j, v j ^ 2 + ⟪∑ j, v j • μ j, resolvent 0 k (∑ j, v j • μ j)⟫_ℝ := by
  have h : ⟪∑ j, v j • μ j, resolvent 0 k (∑ j, v j • μ j)⟫_ℝ =
      ∑ j, v j * ∑ l, ⟪μ j, resolvent 0 k (μ l)⟫_ℝ * v l := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, map_sum, inner_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, real_inner_smul_right]
    ring
  rw [h, dotProduct]
  simp only [gram_mulVec_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- `Γ` is invertible for `k, g > 0`. -/
theorem isUnit_det_gram (hk : 0 < k) (hg : 0 < g) (μ : J → L2) : IsUnit (gram k g μ).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have h := dotProduct_gram_mulVec (k := k) (g := g) μ v
  rw [hMv, dotProduct_zero] at h
  have hpos := inner_resolvent_self_nonneg hk (∑ j, v j • μ j)
  have h2 : 0 ≤ ∑ j, v j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hsq : ∑ j, v j ^ 2 = 0 := by
    have hgi := inv_pos.2 hg
    have : g⁻¹ * ∑ j, v j ^ 2 ≤ 0 := by linarith
    nlinarith
  apply hv
  funext j
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (v j))).1 hsq j
    (Finset.mem_univ _)
  simpa using this

/-- **The Schur complement of the fast restriction** (Woodbury, line 1535): with
`a_j = ⟪μ_j, G_k s⟫` and `Γ = g⁻¹ + (⟪μ_j, G_k μ_l⟫)`,
`⟪s, G_k s⟫ − aᵀΓ⁻¹a = 2⟪s, w⟫ − ‖w‖_k² − g Σ_j ⟪μ_j, w⟫²` at the field `w` of
`s − Σ_j (Γ⁻¹a)_j μ_j`. -/
theorem schur_eq (hk : 0 < k) (hg : 0 < g) (μ : J → L2) (s : L2) :
    ∃ w : H1, ⟪s, resolvent 0 k s⟫_ℝ - (fun j => ⟪μ j, resolvent 0 k s⟫_ℝ) ⬝ᵥ
        ((gram k g μ)⁻¹ *ᵥ fun j => ⟪μ j, resolvent 0 k s⟫_ℝ) =
      2 * ⟪s, toL2 w⟫_ℝ - innerU k w w - g * ∑ j, ⟪μ j, toL2 w⟫_ℝ ^ 2 := by
  set G := LTFixedRank.resolvent 0 k with hG
  set a : J → ℝ := fun j => ⟪μ j, G s⟫_ℝ with ha
  set b := (gram k g μ)⁻¹ *ᵥ a with hb
  have hΓb : gram k g μ *ᵥ b = a := by
    rw [hb, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_det_gram hk hg μ),
      Matrix.one_mulVec]
  obtain ⟨w, hw, hv⟩ := exists_field hk (s - ∑ j, b j • μ j)
  have hμw : ∀ j, ⟪μ j, toL2 w⟫_ℝ = g⁻¹ * b j := by
    intro j
    have h1 := gram_mulVec_apply (k := k) (g := g) μ b j
    rw [hΓb] at h1
    have h2 : ⟪μ j, toL2 w⟫_ℝ = a j - ∑ l, ⟪μ j, G (μ l)⟫_ℝ * b l := by
      rw [hw, map_sub, map_sum, inner_sub_right, inner_sum]
      simp only [map_smul, inner_smul_right, ha]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [h2]
    linarith
  have hww : innerU k w w = ⟪s, toL2 w⟫_ℝ - g⁻¹ * ∑ j, b j ^ 2 := by
    rw [hv w, inner_sub_left, sum_inner]
    simp only [inner_smul_left, RCLike.conj_to_real, hμw, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hsw : ⟪s, toL2 w⟫_ℝ = ⟪s, G s⟫_ℝ - a ⬝ᵥ b := by
    rw [hw, map_sub, map_sum, inner_sub_right, inner_sum]
    congr 1
    simp only [dotProduct, map_smul, inner_smul_right]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [inner_resolvent_comm hk, real_inner_comm]
    simp only [ha, hG]
    ring
  refine ⟨w, ?_⟩
  have hgg : g * ∑ j, (g⁻¹ * b j) ^ 2 = g⁻¹ * ∑ j, b j ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  simp only [hμw]
  rw [hww, hgg, hsw]
  ring

end Schur

/-! ### Completing the square for a source `√P h` -/

section MulSqrt

variable {P : Plane → ℝ}

theorem coeFn_mulSqrt (hPm : Measurable P) (hPb : ∃ B, ∀ y, P y ≤ B) (f : L2) :
    (bddMulL2 (fun y => Real.sqrt (P y)) f : Plane → ℝ) =ᵐ[volume] fun y => Real.sqrt (P y) * f y := by
  obtain ⟨B, hB⟩ := hPb
  have h : Measurable (fun y => Real.sqrt (P y)) ∧ ∃ b : ℝ, ∀ y, |Real.sqrt (P y)| ≤ b :=
    ⟨hPm.sqrt, ⟨Real.sqrt B, fun y => by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (hB y)⟩⟩
  rw [bddMulL2, dite_eq_left_of_eq_true (eq_true h)]
  exact LTFixedRank.coeFn_mulL2 _ _ f

/-- Multiplication by `√P` is symmetric. -/
theorem inner_mulSqrt_comm (hPm : Measurable P) (hPb : ∃ B, ∀ y, P y ≤ B) (f h : L2) :
    ⟪bddMulL2 (fun y => Real.sqrt (P y)) f, h⟫_ℝ = ⟪f, bddMulL2 (fun y => Real.sqrt (P y)) h⟫_ℝ := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulSqrt hPm hPb f, coeFn_mulSqrt hPm hPb h] with y hf hh
  simp only [hf, hh, inner, RCLike.re_to_real, star_trivial]
  ring

theorem norm_mulSqrt_sq (hPm : Measurable P) (hP0 : ∀ y, 0 ≤ P y) (hPb : ∃ B, ∀ y, P y ≤ B)
    (w : L2) : ‖bddMulL2 (fun y => Real.sqrt (P y)) w‖ ^ 2 = ∫ y, P y * w y ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulSqrt hPm hPb w] with y hy
  simp only [hy, inner, RCLike.re_to_real, star_trivial]
  rw [show Real.sqrt (P y) * w y * (Real.sqrt (P y) * w y) =
    Real.sqrt (P y) ^ 2 * w y ^ 2 by ring, Real.sq_sqrt (hP0 y)]

/-- **Completing the square**: `2⟪√P h, w⟫ − ‖h‖² ≤ ∫ P w²`. -/
theorem two_inner_mulSqrt_sub_le (hPm : Measurable P) (hP0 : ∀ y, 0 ≤ P y)
    (hPb : ∃ B, ∀ y, P y ≤ B) (h w : L2) :
    2 * ⟪bddMulL2 (fun y => Real.sqrt (P y)) h, w⟫_ℝ - ‖h‖ ^ 2 ≤ ∫ y, P y * w y ^ 2 := by
  rw [inner_mulSqrt_comm hPm hPb, ← norm_mulSqrt_sq hPm hP0 hPb]
  have := norm_sub_sq_real h (bddMulL2 (fun y => Real.sqrt (P y)) w)
  nlinarith [sq_nonneg ‖h - bddMulL2 (fun y => Real.sqrt (P y)) w‖]

/-- **Completing the square for a neutral input**: if `h ⊥ √P` then
`2⟪√P h, w⟫ − ‖h‖² ≤ ∫ P (w − c)²` for every constant `c`. -/
theorem two_inner_mulSqrt_sub_le_of_orth (hPm : Measurable P) (hP0 : ∀ y, 0 ≤ P y)
    (hPb : ∃ B, ∀ y, P y ≤ B) (hPi : Integrable P) (h w : L2) (c : ℝ)
    (hh : ⟪toL2Fun (fun y => Real.sqrt (P y)), h⟫_ℝ = 0) :
    2 * ⟪bddMulL2 (fun y => Real.sqrt (P y)) h, w⟫_ℝ - ‖h‖ ^ 2 ≤ ∫ y, P y * (w y - c) ^ 2 := by
  have hd : MemLp (fun y => Real.sqrt (P y)) 2 volume := by
    rw [memLp_two_iff_integrable_sq hPm.sqrt.aestronglyMeasurable]
    refine hPi.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [Real.sq_sqrt (hP0 y)]
  set d : L2 := toL2Fun fun y => Real.sqrt (P y) with hd_def
  have hdf : (d : Plane → ℝ) =ᵐ[volume] fun y => Real.sqrt (P y) := by
    rw [hd_def, LTFixedRank.toL2Fun, dite_eq_left_of_eq_true (eq_true hd)]
    exact MemLp.coeFn_toLp hd
  set z : L2 := bddMulL2 (fun y => Real.sqrt (P y)) w - c • d with hz
  have hzf : (z : Plane → ℝ) =ᵐ[volume] fun y => Real.sqrt (P y) * (w y - c) := by
    filter_upwards [Lp.coeFn_sub (bddMulL2 (fun y => Real.sqrt (P y)) w) (c • d), Lp.coeFn_smul c d,
      coeFn_mulSqrt hPm hPb w, hdf] with y h1 h2 h3 h4
    rw [hz, h1, Pi.sub_apply, h2, Pi.smul_apply, h3, h4, smul_eq_mul]
    ring
  have hinner : ⟪bddMulL2 (fun y => Real.sqrt (P y)) h, w⟫_ℝ = ⟪h, z⟫_ℝ := by
    rw [inner_mulSqrt_comm hPm hPb, hz, inner_sub_right, inner_smul_right, real_inner_comm d h,
      hh, mul_zero, sub_zero]
  have hnorm : ‖z‖ ^ 2 = ∫ y, P y * (w y - c) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hzf] with y hy
    simp only [hy, inner, RCLike.re_to_real, star_trivial]
    rw [show Real.sqrt (P y) * (w y - c) * (Real.sqrt (P y) * (w y - c)) =
      Real.sqrt (P y) ^ 2 * (w y - c) ^ 2 by ring, Real.sq_sqrt (hP0 y)]
  rw [hinner, ← hnorm]
  have := norm_sub_sq_real h z
  nlinarith [sq_nonneg ‖h - z‖]

end MulSqrt

end LTSmallExp.Comparison.Squares
