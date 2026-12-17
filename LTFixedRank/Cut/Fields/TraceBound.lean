import Mathlib

/-!
# Power traces under a compression `D ↦ D - M` with `0 ≤ M ≤ D/2`

Paper, Section 4.2, proof of `(deepfar)`: the loss in `tr A^γ` when `A = D - M`,
`0 ≤ M ≤ D/2`, is at most `2γ tr(D^{γ-1} M)`.

The paper differentiates `τ ↦ tr (D - τM)^γ` and uses `(D - τM)^{γ-1} ≤ 2^{1-γ} D^{γ-1}`
(operator antitonicity of `x^{γ-1}`). Here the derivative is replaced by Klein's inequality at
the endpoint (`klein_rpow`: concavity of `x^γ` paired with the doubly stochastic overlap of two
orthonormal bases), and the operator inequality is proved from the Stieltjes representation
`x^{-s} = c_s⁻¹ ∫_0^∞ t^{-s} (x + t)⁻¹ dt` and the variational formula for resolvent forms
(`quadSum_rpow_neg_anti`). Quadratic forms are written through spectral data: an orthonormal
basis `b` and eigenvalues `a`, `quadSum b a w = Σ a_k ⟪b_k, w⟫²`.
-/

open MeasureTheory Set Real
open scoped RealInnerProductSpace

noncomputable section

namespace LTFixedRank

/-! ### The Stieltjes integral `∫_0^∞ t^{-s} / (a + t) dt` -/

/-- `∫_0^∞ t^{-s} / (a + t) dt`. -/
def stieltjesInt (s a : ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), t ^ (-s) / (a + t)

lemma integrableOn_stieltjes {s a : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => t ^ (-s) / (a + t)) (Ioi 0) := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ => t ^ (-s) / (a + t)) volume :=
    (by fun_prop : Measurable fun t : ℝ => t ^ (-s) / (a + t)).aestronglyMeasurable
  have hIoc : IntegrableOn (fun t : ℝ => t ^ (-s)) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  have hIoi : IntegrableOn (fun t : ℝ => t ^ (-s - 1)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · refine Integrable.mono' (hIoc.div_const a) hmeas.restrict ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_
    have h0 : 0 ≤ t ^ (-s) := rpow_nonneg ht.1.le _
    rw [Real.norm_of_nonneg (div_nonneg h0 (by linarith [ht.1]))]
    exact div_le_div_of_nonneg_left h0 ha (by linarith [ht.1])
  · refine Integrable.mono' hIoi hmeas.restrict ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 1 < t) => ?_
    have ht0 : 0 < t := by linarith
    have h0 : 0 ≤ t ^ (-s) := rpow_nonneg ht0.le _
    rw [Real.norm_of_nonneg (div_nonneg h0 (by linarith)), rpow_sub_one ht0.ne']
    exact div_le_div_of_nonneg_left h0 ht0 (by linarith)

lemma stieltjesInt_eq {s a : ℝ} (ha : 0 < a) :
    stieltjesInt s a = a ^ (-s) * stieltjesInt s 1 := by
  have h := integral_comp_mul_left_Ioi (fun t : ℝ => t ^ (-s) / (a + t)) 0 ha
  rw [mul_zero] at h
  have e : ∫ x in Ioi (0 : ℝ), (a * x) ^ (-s) / (a + a * x) =
      ∫ x in Ioi (0 : ℝ), (a ^ (-s) * a⁻¹) * (x ^ (-s) / (1 + x)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
    rw [mul_rpow ha.le hx.le, show a + a * x = a * (1 + x) by ring]
    field_simp
  rw [e, integral_const_mul, smul_eq_mul] at h
  unfold stieltjesInt
  apply mul_left_cancel₀ (inv_ne_zero ha.ne')
  rw [← h]
  ring

lemma stieltjesInt_one_pos {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : 0 < stieltjesInt s 1 := by
  unfold stieltjesInt
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) =>
      div_nonneg (rpow_nonneg ht.le _) (by linarith))
    (integrableOn_stieltjes hs0 hs1 one_pos)]
  have hsub : Ioi (0 : ℝ) ⊆ Function.support (fun t : ℝ => t ^ (-s) / (1 + t)) ∩ Ioi 0 :=
    fun t (ht : 0 < t) => ⟨(div_pos (rpow_pos_of_pos ht _) (by linarith)).ne', ht⟩
  exact lt_of_lt_of_le (by simp) (measure_mono hsub)

/-- Stieltjes representation `a^{-s} = c_s⁻¹ ∫_0^∞ t^{-s} / (a + t) dt`. -/
lemma rpow_neg_eq_stieltjes {s a : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ha : 0 < a) :
    a ^ (-s) = (stieltjesInt s 1)⁻¹ * stieltjesInt s a := by
  rw [stieltjesInt_eq ha, mul_comm (a ^ (-s)), ← mul_assoc,
    inv_mul_cancel₀ (stieltjesInt_one_pos hs0 hs1).ne', one_mul]

lemma integrableOn_stieltjes_sum {χ : Type*} [Fintype χ] {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {c : χ → ℝ} (hc : ∀ k, 0 < c k) (x : χ → ℝ) :
    IntegrableOn (fun t : ℝ => t ^ (-s) * ∑ k, x k ^ 2 / (c k + t)) (Ioi 0) := by
  have e : (fun t : ℝ => t ^ (-s) * ∑ k, x k ^ 2 / (c k + t)) =
      fun t => ∑ k, x k ^ 2 * (t ^ (-s) / (c k + t)) := funext fun t => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [e]
  exact integrable_finsetSum _ fun k _ => (integrableOn_stieltjes hs0 hs1 (hc k)).const_mul _

lemma sum_rpow_neg_mul_sq_eq {χ : Type*} [Fintype χ] {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {c : χ → ℝ} (hc : ∀ k, 0 < c k) (x : χ → ℝ) :
    ∑ k, c k ^ (-s) * x k ^ 2 = (stieltjesInt s 1)⁻¹ *
      ∫ t in Ioi (0 : ℝ), t ^ (-s) * ∑ k, x k ^ 2 / (c k + t) := by
  have hint : ∀ k, IntegrableOn (fun t : ℝ => x k ^ 2 * (t ^ (-s) / (c k + t))) (Ioi 0) :=
    fun k => (integrableOn_stieltjes hs0 hs1 (hc k)).const_mul _
  have e : ∀ t, t ^ (-s) * ∑ k, x k ^ 2 / (c k + t) =
      ∑ k, x k ^ 2 * (t ^ (-s) / (c k + t)) := fun t => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  simp_rw [e]
  rw [integral_finsetSum _ fun k _ => hint k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, rpow_neg_eq_stieltjes hs0 hs1 (hc k)]
  unfold stieltjesInt
  ring

/-! ### Quadratic forms through spectral data -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- `Σ_k a_k ⟪b_k, w⟫²`: the quadratic form with eigenbasis `b` and eigenvalues `a`. -/
def quadSum (b : OrthonormalBasis ι ℝ E) (a : ι → ℝ) (w : E) : ℝ := ∑ k, a k * ⟪b k, w⟫ ^ 2

lemma sum_inner_sq (b : OrthonormalBasis ι ℝ E) (w : E) : ∑ k, ⟪b k, w⟫ ^ 2 = ‖w‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner w w]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [real_inner_comm w, sq]

lemma quadSum_add_const (b : OrthonormalBasis ι ℝ E) (a : ι → ℝ) (t : ℝ) (w : E) :
    quadSum b (fun k => a k + t) w = quadSum b a w + t * ‖w‖ ^ 2 := by
  rw [quadSum, quadSum, ← sum_inner_sq b, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma quadSum_basis [DecidableEq ι] (b : OrthonormalBasis ι ℝ E) (a : ι → ℝ) (j : ι) :
    quadSum b a (b j) = a j := by
  rw [quadSum, Finset.sum_eq_single j]
  · rw [real_inner_self_eq_norm_sq, b.orthonormal.1 j]; ring
  · intro k _ hkj
    rw [b.orthonormal.2 hkj]; ring
  · simp

/-- Upper half of the variational formula `⟪v, A⁻¹ v⟫ = sup_w (2⟪v,w⟫ - ⟪w, A w⟫)`. -/
lemma two_inner_sub_quadSum_le (b : OrthonormalBasis ι ℝ E) {a : ι → ℝ} (ha : ∀ k, 0 < a k)
    (v w : E) : 2 * ⟪v, w⟫ - quadSum b a w ≤ ∑ k, ⟪b k, v⟫ ^ 2 / a k := by
  rw [← b.sum_inner_mul_inner v w, quadSum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [le_div_iff₀ (ha k), real_inner_comm (b k) v]
  nlinarith [sq_nonneg (⟪b k, v⟫ - a k * ⟪b k, w⟫), ha k]

/-- Attainment in the variational formula for resolvent forms. -/
lemma two_inner_sub_quadSum_eq [DecidableEq ι] (b : OrthonormalBasis ι ℝ E) {a : ι → ℝ}
    (ha : ∀ k, 0 < a k) (v : E) :
    2 * ⟪v, ∑ k, (⟪b k, v⟫ / a k) • b k⟫ - quadSum b a (∑ k, (⟪b k, v⟫ / a k) • b k) =
      ∑ k, ⟪b k, v⟫ ^ 2 / a k := by
  have hc : ∀ j, ⟪b j, ∑ k, (⟪b k, v⟫ / a k) • b k⟫ = ⟪b j, v⟫ / a j := fun j =>
    b.orthonormal.inner_right_fintype _ j
  rw [inner_sum, quadSum]
  simp only [inner_smul_right, hc, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [real_inner_comm v]
  field_simp [(ha k).ne']
  ring

/-- **Operator antitonicity of `x^{-s}`, `0 < s < 1`** (Löwner–Heinz), for quadratic forms
given by spectral data: `B ≤ A` with positive spectra implies `A^{-s} ≤ B^{-s}`. -/
theorem quadSum_rpow_neg_anti [DecidableEq ι] (ψ : OrthonormalBasis ι ℝ E) {a : ι → ℝ}
    (ha : ∀ k, 0 < a k) (φ : OrthonormalBasis κ ℝ E) {b : κ → ℝ} (hb : ∀ l, 0 < b l)
    (hle : ∀ w, quadSum φ b w ≤ quadSum ψ a w) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (v : E) :
    quadSum ψ (fun k => a k ^ (-s)) v ≤ quadSum φ (fun l => b l ^ (-s)) v := by
  -- resolvent comparison at every `t > 0`
  have hres : ∀ t : ℝ, 0 < t →
      ∑ k, ⟪ψ k, v⟫ ^ 2 / (a k + t) ≤ ∑ l, ⟪φ l, v⟫ ^ 2 / (b l + t) := by
    intro t ht
    have hat : ∀ k, 0 < a k + t := fun k => by linarith [ha k]
    have hbt : ∀ l, 0 < b l + t := fun l => by linarith [hb l]
    set w := ∑ k, (⟪ψ k, v⟫ / (a k + t)) • ψ k
    rw [← two_inner_sub_quadSum_eq ψ hat v]
    refine le_trans ?_ (two_inner_sub_quadSum_le φ hbt v w)
    rw [quadSum_add_const, quadSum_add_const]
    linarith [hle w]
  have hl := sum_rpow_neg_mul_sq_eq hs0 hs1 ha fun k => ⟪ψ k, v⟫
  have hr := sum_rpow_neg_mul_sq_eq hs0 hs1 hb fun l => ⟪φ l, v⟫
  unfold quadSum
  rw [hl, hr]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (stieltjesInt_one_pos hs0 hs1).le)
  refine setIntegral_mono_on (integrableOn_stieltjes_sum hs0 hs1 ha _)
    (integrableOn_stieltjes_sum hs0 hs1 hb _) measurableSet_Ioi
    fun t (ht : 0 < t) => ?_
  exact mul_le_mul_of_nonneg_left (hres t ht) (rpow_nonneg ht.le _)

/-- **Klein's inequality** for the concave function `x^γ`: with `D = (ε, d)` and `A = (ψ, a)`,
`tr D^γ ≤ tr A^γ + γ Σ_k a_k^{γ-1} (⟪ψ_k, D ψ_k⟫ - a_k)`. -/
theorem klein_rpow {ι' : Type*} [Fintype ι'] (ε : OrthonormalBasis ι' ℝ E) {d : ι' → ℝ}
    (hd : ∀ i, 0 < d i) (ψ : OrthonormalBasis ι ℝ E) {a : ι → ℝ} (ha : ∀ k, 0 < a k)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∑ i, d i ^ γ ≤ ∑ k, a k ^ γ + γ * ∑ k, a k ^ (γ - 1) * (quadSum ε d (ψ k) - a k) := by
  have hw : ∀ i, ∑ k, ⟪ε i, ψ k⟫ ^ 2 = 1 := fun i => by
    have := sum_inner_sq ψ (ε i)
    rw [ε.orthonormal.1 i, one_pow] at this
    rw [← this]; exact Finset.sum_congr rfl fun k _ => by rw [real_inner_comm]
  have hw' : ∀ k, ∑ i, ⟪ε i, ψ k⟫ ^ 2 = 1 := fun k => by
    rw [sum_inner_sq ε (ψ k), ψ.orthonormal.1 k, one_pow]
  -- tangent line bound `d^γ ≤ a^γ + γ a^{γ-1} (d - a)`
  have htan : ∀ (x y : ℝ), 0 < x → 0 < y → y ^ γ ≤ x ^ γ + γ * x ^ (γ - 1) * (y - x) := by
    intro x y hx hy
    have h := rpow_one_add_le_one_add_mul_self (s := y / x - 1) (p := γ)
      (by have := div_pos hy hx; linarith) hγ0.le hγ1.le
    rw [add_sub_cancel, div_rpow hy.le hx.le] at h
    have hxγ : 0 < x ^ γ := rpow_pos_of_pos hx γ
    rw [div_le_iff₀ hxγ] at h
    have e : x ^ (γ - 1) = x ^ γ / x := rpow_sub_one hx.ne' γ
    rw [e]
    have : x ^ γ * (1 + γ * (y / x - 1)) = x ^ γ + γ * (x ^ γ / x) * (y - x) := by
      field_simp
    linarith
  calc ∑ i, d i ^ γ = ∑ i, ∑ k, ⟪ε i, ψ k⟫ ^ 2 * d i ^ γ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_mul, hw i, one_mul]
    _ ≤ ∑ i, ∑ k, ⟪ε i, ψ k⟫ ^ 2 * (a k ^ γ + γ * a k ^ (γ - 1) * (d i - a k)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (htan _ _ (ha k) (hd i)) (sq_nonneg _)
    _ = ∑ k, (a k ^ γ * ∑ i, ⟪ε i, ψ k⟫ ^ 2 + γ * a k ^ (γ - 1) *
          (∑ i, d i * ⟪ε i, ψ k⟫ ^ 2 - a k * ∑ i, ⟪ε i, ψ k⟫ ^ 2)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ k, a k ^ γ + γ * ∑ k, a k ^ (γ - 1) * (quadSum ε d (ψ k) - a k) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hw' k, quadSum]; ring

/-- **Trace bound for the compression loss.** Let `D = (ε, d)`, `A = (ψ, a)` and `M = (φ, μ)`
with `d, a > 0`, `μ ≥ 0`, `M = D - A` as forms and `D/2 ≤ A`. Then for `0 < γ < 1`
`tr D^γ - 2^{1-γ} γ Σ_i d_i^{γ-1} ⟪ε_i, M ε_i⟫ ≤ tr A^γ`. -/
theorem quadSum_rpow_sub_le [DecidableEq ι] {ι' ρ : Type*} [Fintype ι'] [Fintype ρ]
    (ε : OrthonormalBasis ι' ℝ E) {d : ι' → ℝ} (hd : ∀ i, 0 < d i)
    (ψ : OrthonormalBasis ι ℝ E) {a : ι → ℝ} (ha : ∀ k, 0 < a k)
    (φ : OrthonormalBasis ρ ℝ E) {μ : ρ → ℝ} (hμ : ∀ r, 0 ≤ μ r)
    (hM : ∀ w, quadSum φ μ w = quadSum ε d w - quadSum ψ a w)
    (hhalf : ∀ w, quadSum ε (fun i => d i / 2) w ≤ quadSum ψ a w)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∑ i, d i ^ γ - 2 ^ (1 - γ) * γ * ∑ i, d i ^ (γ - 1) * quadSum φ μ (ε i) ≤ ∑ k, a k ^ γ := by
  classical
  have hK := klein_rpow ε hd ψ ha hγ0 hγ1
  have hs0 : 0 < 1 - γ := by linarith
  have hs1 : 1 - γ < 1 := by linarith
  have hd2 : ∀ i, 0 < d i / 2 := fun i => by linarith [hd i]
  -- `Σ_k a_k^{γ-1} ⟪ψ_k, M ψ_k⟫ ≤ 2^{1-γ} Σ_i d_i^{γ-1} ⟪ε_i, M ε_i⟫`
  have htr : ∑ k, a k ^ (γ - 1) * quadSum φ μ (ψ k) ≤
      2 ^ (1 - γ) * ∑ i, d i ^ (γ - 1) * quadSum φ μ (ε i) := by
    have hLH : ∀ r, quadSum ψ (fun k => a k ^ (-(1 - γ))) (φ r) ≤
        quadSum ε (fun i => (d i / 2) ^ (-(1 - γ))) (φ r) := fun r =>
      quadSum_rpow_neg_anti ψ ha ε hd2 hhalf hs0 hs1 (φ r)
    have e1 : ∑ k, a k ^ (γ - 1) * quadSum φ μ (ψ k) =
        ∑ r, μ r * quadSum ψ (fun k => a k ^ (-(1 - γ))) (φ r) := by
      simp only [quadSum, Finset.mul_sum, neg_sub]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => by
        rw [real_inner_comm]; ring
    have e2 : 2 ^ (1 - γ) * ∑ i, d i ^ (γ - 1) * quadSum φ μ (ε i) =
        ∑ r, μ r * quadSum ε (fun i => (d i / 2) ^ (-(1 - γ))) (φ r) := by
      simp only [quadSum, Finset.mul_sum, neg_sub]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => ?_
      have h2 : (0 : ℝ) < 2 ^ (γ - 1) := rpow_pos_of_pos two_pos _
      rw [div_rpow (hd i).le zero_le_two, real_inner_comm,
        show (1 : ℝ) - γ = -(γ - 1) by ring, rpow_neg zero_le_two]
      field_simp
    rw [e1, e2]
    exact Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hLH r) (hμ r)
  have hKM : ∑ k, a k ^ (γ - 1) * (quadSum ε d (ψ k) - a k) =
      ∑ k, a k ^ (γ - 1) * quadSum φ μ (ψ k) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hM, quadSum_basis]
  rw [hKM] at hK
  nlinarith [mul_le_mul_of_nonneg_left htr hγ0.le]

/-! ### Symmetric operators -/

section Symmetric

variable [FiniteDimensional ℝ E] {n : ℕ} (hn : Module.finrank ℝ E = n) {T : E →ₗ[ℝ] E}
  (hT : T.IsSymmetric)

include hT in
/-- Spectral expansion `⟪w, T w⟫ = Σ_k λ_k ⟪b_k, w⟫²` in the sorted eigenbasis. -/
lemma inner_apply_eq_quadSum (w : E) :
    ⟪w, T w⟫ = quadSum (hT.eigenvectorBasis hn) (hT.eigenvalues hn) w := by
  set b := hT.eigenvectorBasis hn
  have hTw : T w = ∑ k, (hT.eigenvalues hn k * ⟪b k, w⟫) • b k := by
    conv_lhs => rw [← b.sum_repr' w]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, hT.apply_eigenvectorBasis, smul_smul]
    simp only [RCLike.ofReal_real_eq_id, id, mul_comm]
    rfl
  rw [hTw, inner_sum, quadSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_smul_right, real_inner_comm w]; ring

include hT in
lemma eigenvalues_eq_inner (k : Fin n) :
    hT.eigenvalues hn k = ⟪hT.eigenvectorBasis hn k, T (hT.eigenvectorBasis hn k)⟫ := by
  rw [inner_apply_eq_quadSum hn hT, quadSum_basis]

include hT in
/-- Rayleigh–Ritz on the span of the top `j + 1` eigenvectors. -/
lemma eigenvalues_mul_norm_sq_le (j : Fin n) {c : E}
    (hc : c ∈ Submodule.span ℝ (Set.range fun t : Fin (j + 1) =>
      hT.eigenvectorBasis hn (Fin.castLE j.2 t))) :
    hT.eigenvalues hn j * ‖c‖ ^ 2 ≤ ⟪c, T c⟫ := by
  set b := hT.eigenvectorBasis hn
  have h0 : ∀ k : Fin n, j < k → ⟪b k, c⟫ = 0 := by
    intro k hk
    have hle : Submodule.span ℝ (Set.range fun t : Fin (j + 1) => b (Fin.castLE j.2 t)) ≤
        LinearMap.ker (innerₛₗ ℝ (b k)) := by
      rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, innerₛₗ_apply_apply]
      refine b.orthonormal.2 fun h => ?_
      have := congrArg Fin.val h
      simp only [Fin.val_castLE] at this
      have := t.2
      have : (j : ℕ) < k := hk
      omega
    exact hle hc
  rw [inner_apply_eq_quadSum hn hT, quadSum, ← sum_inner_sq b, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rcases le_or_gt k j with hk | hk
  · exact mul_le_mul_of_nonneg_right (hT.eigenvalues_antitone hn hk) (sq_nonneg _)
  · rw [h0 k hk]; ring_nf; rfl

include hT in
/-- **Compression trace bound.** If `D/2 ≤ T ≤ D` as forms, `D = (ε, d)` with `d > 0`, then for
`0 < γ < 1`: `Σ d_i^γ - 2γ Σ d_i^{γ-1} ⟪ε_i, (D - T) ε_i⟫ ≤ Σ_k λ_k(T)^γ`. -/
theorem sum_rpow_sub_le_eigenvalues {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (ε : OrthonormalBasis ι' ℝ E) {d : ι' → ℝ} (hd : ∀ i, 0 < d i)
    (hTD : ∀ w, ⟪w, T w⟫ ≤ quadSum ε d w) (hhalf : ∀ w, quadSum ε (fun i => d i / 2) w ≤ ⟪w, T w⟫)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∑ i, d i ^ γ - 2 * γ * ∑ i, d i ^ (γ - 1) * (d i - ⟪ε i, T (ε i)⟫) ≤
      ∑ k, hT.eigenvalues hn k ^ γ := by
  set ψ := hT.eigenvectorBasis hn
  set a := hT.eigenvalues hn
  have hqT : ∀ w, ⟪w, T w⟫ = quadSum ψ a w := inner_apply_eq_quadSum hn hT
  have hpos : ∀ w : E, ‖w‖ = 1 → 0 < quadSum ε (fun i => d i / 2) w := by
    intro w hw
    have hs := sum_inner_sq ε w
    rw [hw, one_pow] at hs
    obtain ⟨i, -, hi⟩ : ∃ i ∈ Finset.univ, ⟪ε i, w⟫ ^ 2 ≠ 0 := by
      by_contra! h
      rw [Finset.sum_eq_zero h] at hs; exact zero_ne_one hs
    refine Finset.sum_pos' (fun i _ => mul_nonneg (by linarith [hd i]) (sq_nonneg _))
      ⟨i, Finset.mem_univ _, mul_pos (by linarith [hd i]) (lt_of_le_of_ne (sq_nonneg _) hi.symm)⟩
  have ha : ∀ k, 0 < a k := fun k => by
    have := hhalf (ψ k)
    rw [← eigenvalues_eq_inner hn hT k] at this
    exact lt_of_lt_of_le (hpos _ (ψ.orthonormal.1 k)) this
  -- the operator `D`
  let Dop : E →ₗ[ℝ] E := ∑ i, d i • (innerₛₗ ℝ (ε i)).smulRight (ε i)
  have hDop : ∀ x, Dop x = ∑ i, (d i * ⟪ε i, x⟫) • ε i := fun x => by
    simp [Dop, smul_smul]
  have hDq : ∀ x y, ⟪x, Dop y⟫ = ∑ i, d i * ⟪ε i, x⟫ * ⟪ε i, y⟫ := fun x y => by
    rw [hDop, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_right, real_inner_comm x]; ring
  have hDsym : Dop.IsSymmetric := fun x y => by
    rw [real_inner_comm, hDq, hDq]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hS := hDsym.sub hT
  set φ := hS.eigenvectorBasis hn
  set μ := hS.eigenvalues hn
  have hSq : ∀ w, ⟪w, (Dop - T) w⟫ = quadSum ε d w - ⟪w, T w⟫ := fun w => by
    rw [LinearMap.sub_apply, inner_sub_right, hDq, quadSum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have hμ : ∀ r, 0 ≤ μ r := fun r => by
    show 0 ≤ hS.eigenvalues hn r
    rw [eigenvalues_eq_inner hn hS, hSq]; linarith [hTD (φ r)]
  have hM : ∀ w, quadSum φ μ w = quadSum ε d w - quadSum ψ a w := fun w => by
    rw [← inner_apply_eq_quadSum hn hS, hSq, hqT]
  have hhalf' : ∀ w, quadSum ε (fun i => d i / 2) w ≤ quadSum ψ a w := fun w => by
    rw [← hqT]; exact hhalf w
  have key := quadSum_rpow_sub_le ε hd ψ ha φ hμ hM hhalf' hγ0 hγ1
  have hdiag : ∀ i, quadSum φ μ (ε i) = d i - ⟪ε i, T (ε i)⟫ := fun i => by
    rw [hM, quadSum_basis, ← hqT]
  simp only [hdiag] at key
  have hnn : 0 ≤ ∑ i, d i ^ (γ - 1) * (d i - ⟪ε i, T (ε i)⟫) := by
    refine Finset.sum_nonneg fun i _ => mul_nonneg (rpow_nonneg (hd i).le _) ?_
    rw [← hdiag, hM]
    rw [← hqT]
    have := hTD (ε i)
    linarith
  have h2 : (2 : ℝ) ^ (1 - γ) ≤ 2 := by
    calc (2 : ℝ) ^ (1 - γ) ≤ 2 ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      _ = 2 := rpow_one 2
  nlinarith [mul_le_mul_of_nonneg_right h2 (mul_nonneg hγ0.le hnn)]

end Symmetric

end LTFixedRank
