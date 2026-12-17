import LTSmallExp.Local.Separation.Cluster.Heat
import LTSmallExp.Local.Separation.Cluster.NegTrace
import LTSmallExp.Trace.Gap

/-!
# The forms of the cluster matrices (paper, lines 843–872)

For distinct points `p_l` with marks `s_l`, a centre `c` and a radius `r₀`, let
`y_l = r₀⁻¹ (p_l - c)` (`rescale`), `q = Σ v_l` and `A₀[v] = A[v] + q² log r₀` with `A` the static
matrix. Writing `K₀(tρ) = log(c_B/(tρ)) - φ(tρ)` and inserting the heat-kernel formula for `φ`:

  `M(t/r₀)[v] = A₀[v] - q² log t - I(t)/2`   (`quadForm_markMatrix`),

with `I(t)` the time integral of the heat form of the `y_l` (`heatInt`). Consequently `M(t/r₀)`
decreases in `t ≥ 1` (`quadForm_markMatrix_le`), and the estimates for `I(1)`, `I(ε)` together with
a lower bound for `A₀` give `M(ε/r₀) ⪰ θ M(1/r₀) - δ` (`quad_lower`). The last part prepares the
use of (static) on `v - q e_i` for a site `i` outside the cluster (`quad_sub_single`,
`quad_extend`).
-/

open MeasureTheory Set Filter Real Matrix

noncomputable section

namespace LTSmallExp.Local.Cluster

open LTFixedRank (besselK0)

theorem cB_pos : 0 < cB := by unfold cB; positivity

section Matrices

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem quad_eq_sum (M : Matrix ι ι ℝ) (v : ι → ℝ) :
    v ⬝ᵥ M *ᵥ v = ∑ l, ∑ m, v l * v m * M l m := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring

omit [DecidableEq ι] in
theorem sq_sum_eq (v : ι → ℝ) : (∑ l, v l) ^ 2 = ∑ l, ∑ m, v l * v m := by
  rw [sq, Finset.sum_mul_sum]

omit [Fintype ι] in
theorem submatrix_markMatrix {κ : Type*} [DecidableEq κ] {f : κ → ι} (hf : Function.Injective f)
    (s : ι → ℝ) (x : ι → Plane) (z : ℝ) :
    (Trace.markMatrix s x z).submatrix f f = Trace.markMatrix (s ∘ f) (x ∘ f) z := by
  ext a b
  simp only [Matrix.submatrix_apply, Trace.markMatrix, Trace.yukawaMatrix, Matrix.of_apply,
    Function.comp_apply, hf.eq_iff]

omit [Fintype ι] in
theorem submatrix_staticMat {κ : Type*} [DecidableEq κ] {f : κ → ι} (hf : Function.Injective f)
    (s : ι → ℝ) (x : ι → Plane) :
    (staticMat s x).submatrix f f = staticMat (s ∘ f) (x ∘ f) := by
  ext a b
  simp only [Matrix.submatrix_apply, staticMat, Matrix.of_apply, Function.comp_apply, hf.eq_iff]

/-- The rescaled points `y_l = r₀⁻¹ (p_l - c)`. -/
def rescale {κ : Type*} (p : κ → Plane) (c : Plane) (r₀ : ℝ) (l : κ) : Plane :=
  r₀⁻¹ • (p l - c)

theorem norm_rescale_sub {κ : Type*} (p : κ → Plane) (c : Plane) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (l m : κ) : ‖rescale p c r₀ l - rescale p c r₀ m‖ = r₀⁻¹ * ‖p l - p m‖ := by
  rw [rescale, rescale, ← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 hr₀)]

/-- `M(t/r₀)[v] = A[v] + q² (log r₀ - log t) - I(t)/2`. -/
theorem quadForm_markMatrix (s : ι → ℝ) {p : ι → Plane} (hp : Function.Injective p) (c : Plane)
    {r₀ t : ℝ} (hr₀ : 0 < r₀) (ht : 0 < t) (v : ι → ℝ) :
    v ⬝ᵥ Trace.markMatrix s p (Real.log (t / r₀)) *ᵥ v =
      v ⬝ᵥ staticMat s p *ᵥ v + (∑ l, v l) ^ 2 * (Real.log r₀ - Real.log t) -
        2⁻¹ * heatInt (heatForm (rescale p c r₀) v) ((∑ l, v l) ^ 2) t := by
  set y := rescale p c r₀ with hydef
  set k : ι → ι → ℝ → ℝ := fun l m u =>
    u⁻¹ * ((1 - Real.exp (-(t ^ 2 * u))) * (Real.exp (-(‖y l - y m‖ ^ 2 / (4 * u))) - 1))
    with hkdef
  set Φ : ι → ι → ℝ := fun l m => 2⁻¹ * ∫ u in Ioi (0 : ℝ), k l m u with hΦdef
  have hρ : ∀ l m, l ≠ m → 0 < ‖y l - y m‖ := by
    intro l m hlm
    rw [hydef, norm_rescale_sub p c hr₀]
    exact mul_pos (inv_pos.2 hr₀) (norm_pos_iff.2 (sub_ne_zero.2 (hp.ne hlm)))
  have hkk : ∀ l, k l l = fun _ => 0 := by
    intro l; funext u; simp [hkdef]
  have hk : ∀ l m, IntegrableOn (k l m) (Ioi 0) := by
    intro l m
    by_cases hlm : l = m
    · rw [hlm, hkk]; exact integrableOn_zero
    · exact (logDiff_eq_integral ht (hρ l m hlm)).1
  have hentry : ∀ l m, Trace.markMatrix s p (Real.log (t / r₀)) l m =
      staticMat s p l m + (Real.log r₀ - Real.log t) - Φ l m := by
    intro l m
    by_cases hlm : l = m
    · subst hlm
      have hΦ : Φ l l = 0 := by simp only [hΦdef, hkk, integral_zero, mul_zero]
      simp only [Trace.markMatrix, Trace.yukawaMatrix, Matrix.of_apply, ↓reduceIte, staticMat, hΦ,
        Real.log_div ht.ne' hr₀.ne']
      ring
    · have hd : 0 < ‖p l - p m‖ := norm_pos_iff.2 (sub_ne_zero.2 (hp.ne hlm))
      have hΦ : Φ l m = Real.log (cB / (t * ‖y l - y m‖)) - besselK0 (t * ‖y l - y m‖) :=
        (logDiff_eq_integral ht (hρ l m hlm)).2.symm
      have hty : t * ‖y l - y m‖ = Real.exp (Real.log (t / r₀)) * ‖p l - p m‖ := by
        rw [Real.exp_log (div_pos ht hr₀), hydef, norm_rescale_sub p c hr₀]
        ring
      simp only [Trace.markMatrix, Trace.yukawaMatrix, Matrix.of_apply, hlm, ↓reduceIte, staticMat,
        hΦ, hty]
      rw [Real.exp_log (div_pos ht hr₀), Real.log_div cB_pos.ne' hd.ne',
        Real.log_div cB_pos.ne' (mul_pos (div_pos ht hr₀) hd).ne',
        Real.log_mul (div_pos ht hr₀).ne' hd.ne', Real.log_div ht.ne' hr₀.ne']
      ring
  have hsumΦ : ∑ l, ∑ m, v l * v m * Φ l m =
      2⁻¹ * heatInt (heatForm y v) ((∑ l, v l) ^ 2) t := by
    have e : ∀ u, heatKer (heatForm y v) ((∑ l, v l) ^ 2) t u =
        ∑ l, ∑ m, v l * v m * k l m u := by
      intro u
      have e1 : heatForm y v u - (∑ l, v l) ^ 2 = ∑ l, ∑ m,
          v l * v m * (Real.exp (-(‖y l - y m‖ ^ 2 / (4 * u))) - 1) := by
        rw [sq_sum_eq, heatForm, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun m _ => by ring
      rw [heatKer, e1, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by simp only [hkdef]; ring
    rw [heatInt]
    simp_rw [e]
    rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun m _ => (hk l m).const_mul _,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_finsetSum _ fun m _ => (hk l m).const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_const_mul, hΦdef]
    ring
  rw [← hsumΦ, quad_eq_sum, quad_eq_sum, sq_sum_eq]
  simp_rw [hentry]
  have e2 : ∀ l m, v l * v m * (staticMat s p l m + (Real.log r₀ - Real.log t) - Φ l m) =
      v l * v m * staticMat s p l m + (v l * v m) * (Real.log r₀ - Real.log t) -
        v l * v m * Φ l m := fun l m => by ring
  simp_rw [e2, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]

/-- `M(t/r₀) ⪯ M(1/r₀)` for `t ≥ 1`. -/
theorem quadForm_markMatrix_le (s : ι → ℝ) {p : ι → Plane} (hp : Function.Injective p)
    (c : Plane) {r₀ t : ℝ} (hr₀ : 0 < r₀) (ht : 1 ≤ t) (v : ι → ℝ) {N K M : ℝ}
    (h : HeatData (heatForm (rescale p c r₀) v) ((∑ l, v l) ^ 2) N K M) :
    v ⬝ᵥ Trace.markMatrix s p (Real.log (t / r₀)) *ᵥ v ≤
      v ⬝ᵥ Trace.markMatrix s p (Real.log (1 / r₀)) *ᵥ v := by
  rw [quadForm_markMatrix s hp c hr₀ (by linarith) v, quadForm_markMatrix s hp c hr₀ one_pos v,
    Real.log_one]
  have := h.heatInt_sub_ge ht
  linarith

end Matrices

/-- The lower bound `B_ε - θ B₁ ≥ -δ |v|²` from the bounds for `A₀`, `I(1)` and `I(ε)`. Here
`a = A₀[v]`, `B_ε = a - q² log ε - I(ε)/2` and `B₁ = a - I(1)/2`. -/
theorem quad_lower {a q E N vv Iε I₁ θ ε δ 𝔡 CA U K₁ KL Pinv : ℝ}
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (h𝔡 : 0 ≤ 𝔡) (hU : 0 ≤ U + 1) (hN : 0 ≤ N) (hvv : 0 ≤ vv)
    (hA : q ^ 2 * (𝔡 / 2 - CA) - 2 * q * E - δ * (vv + q ^ 2) ≤ a)
    (hE : E ^ 2 ≤ KL * Pinv ^ 2 * N)
    (hI₁ : N / 2 - (U + 1) * q ^ 2 ≤ I₁)
    (hIε : |Iε| ≤ ε ^ 2 * (Real.exp 1 * N + q ^ 2) +
      K₁ * N * ε ^ 2 * (Real.log (ε ^ 2)⁻¹ + 1))
    (hc1 : |CA| + 3 + (U + 1) / 2 ≤ Real.log ε⁻¹)
    (hc2 : KL * Pinv ^ 2 ≤
      θ / 4 - ε ^ 2 * Real.exp 1 / 2 - K₁ * ε ^ 2 * (Real.log (ε ^ 2)⁻¹ + 1) / 2) :
    θ * (a - 2⁻¹ * I₁) - δ * vv ≤ a - q ^ 2 * Real.log ε - 2⁻¹ * Iε := by
  have h1θ : 0 ≤ 1 - θ := by linarith
  have hq := sq_nonneg q
  have hε2 : ε ^ 2 ≤ 1 := by nlinarith
  have hA' := mul_le_mul_of_nonneg_left hA h1θ
  have hP1 : -(q ^ 2 * |CA|) ≤ (1 - θ) * (q ^ 2 * (𝔡 / 2 - CA)) := by
    have h3 : 0 ≤ 𝔡 / 2 - CA + |CA| := by linarith [le_abs_self CA]
    have h1 : 0 ≤ q ^ 2 * (𝔡 / 2 - CA) + q ^ 2 * |CA| := by
      have := mul_nonneg hq h3
      linarith
    have h2 : 0 ≤ q ^ 2 * |CA| := mul_nonneg hq (abs_nonneg _)
    nlinarith [mul_nonneg h1θ h1, mul_nonneg hθ.le h2]
  have hP2 : (1 - θ) * (δ * (vv + q ^ 2)) ≤ δ * vv + q ^ 2 := by
    have h1 : 0 ≤ δ * (vv + q ^ 2) := mul_nonneg hδ (by linarith)
    have h2 : (1 - θ) * (δ * (vv + q ^ 2)) ≤ δ * (vv + q ^ 2) :=
      mul_le_of_le_one_left h1 (by linarith)
    nlinarith
  have hP3 : 2 * (1 - θ) * q * E ≤ q ^ 2 + KL * Pinv ^ 2 * N := by
    have h2 : 2 * q * E ≤ q ^ 2 + E ^ 2 := by nlinarith [sq_nonneg (q - E)]
    have h3 : (1 - θ) * (2 * q * E) ≤ (1 - θ) * (q ^ 2 + E ^ 2) :=
      mul_le_mul_of_nonneg_left h2 h1θ
    have h4 : (1 - θ) * (q ^ 2 + E ^ 2) ≤ q ^ 2 + E ^ 2 :=
      mul_le_of_le_one_left (by positivity) (by linarith)
    nlinarith
  have hlogε : Real.log ε = -Real.log ε⁻¹ := by rw [Real.log_inv, neg_neg]
  have hc1' : q ^ 2 * (|CA| + 3 + (U + 1) / 2) ≤ q ^ 2 * Real.log ε⁻¹ :=
    mul_le_mul_of_nonneg_left hc1 hq
  have hIε' := le_abs_self Iε
  have hεq : ε ^ 2 * q ^ 2 ≤ q ^ 2 := mul_le_of_le_one_left hq hε2
  have hI₁' : θ * (N / 2 - (U + 1) * q ^ 2) ≤ θ * I₁ := mul_le_mul_of_nonneg_left hI₁ hθ.le
  have hθU : θ * ((U + 1) * q ^ 2) ≤ (U + 1) * q ^ 2 :=
    mul_le_of_le_one_left (mul_nonneg hU hq) hθ1
  have hc2' : KL * Pinv ^ 2 * N ≤ (θ / 4 - ε ^ 2 * Real.exp 1 / 2 -
      K₁ * ε ^ 2 * (Real.log (ε ^ 2)⁻¹ + 1) / 2) * N := mul_le_mul_of_nonneg_right hc2 hN
  rw [hlogε]
  linarith

section Static

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `(V - q e_i)[S] = S[V] - 2q (S V)_i + q² S_ii` for a symmetric `S`. -/
theorem quad_sub_single (S : Matrix ι ι ℝ) (hS : ∀ l k, S l k = S k l) (V : ι → ℝ) (i : ι)
    (q : ℝ) :
    (V - q • Pi.single i 1) ⬝ᵥ S *ᵥ (V - q • Pi.single i 1) =
      V ⬝ᵥ S *ᵥ V - 2 * q * (S *ᵥ V) i + q ^ 2 * S i i := by
  have h1 : V ⬝ᵥ S *ᵥ Pi.single i 1 = (S *ᵥ V) i := by
    simp only [dotProduct, Matrix.mulVec, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact Finset.sum_congr rfl fun l _ => by rw [hS, mul_comm]
  have h2 : Pi.single i 1 ⬝ᵥ S *ᵥ V = (S *ᵥ V) i := by
    simp only [dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  have h3 : Pi.single i (1 : ℝ) ⬝ᵥ S *ᵥ Pi.single i 1 = S i i := by
    simp only [dotProduct, Matrix.mulVec, Pi.single_apply, mul_ite, mul_one, mul_zero,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, h1, h2, h3]
  ring

/-- Extension by zero from a subset. -/
def extend (J : Finset ι) (v : J → ℝ) (l : ι) : ℝ :=
  if h : l ∈ J then v ⟨l, h⟩ else 0

theorem sum_extend_mul (J : Finset ι) (v : J → ℝ) (F : ι → ℝ) :
    ∑ l, extend J v l * F l = ∑ l : J, v l * F l := by
  rw [← Finset.sum_subset (Finset.subset_univ J) fun l _ hl => by simp [extend, hl],
    ← Finset.sum_coe_sort J]
  exact Finset.sum_congr rfl fun l _ => by simp [extend, l.2]

theorem sum_extend (J : Finset ι) (v : J → ℝ) : ∑ l, extend J v l = ∑ l : J, v l := by
  simpa using sum_extend_mul J v (fun _ => 1)

theorem extend_dotProduct (J : Finset ι) (v : J → ℝ) :
    extend J v ⬝ᵥ extend J v = v ⬝ᵥ v := by
  simp only [dotProduct]
  rw [sum_extend_mul]
  exact Finset.sum_congr rfl fun l _ => by simp [extend, l.2]

theorem quad_extend (J : Finset ι) (v : J → ℝ) (S : Matrix ι ι ℝ) :
    extend J v ⬝ᵥ S *ᵥ extend J v =
      v ⬝ᵥ (S.submatrix (Subtype.val : J → ι) Subtype.val) *ᵥ v := by
  rw [quad_eq_sum, quad_eq_sum]
  have e : ∀ l, ∑ m, extend J v l * extend J v m * S l m =
      extend J v l * ∑ m, extend J v m * S l m := fun l => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
  simp_rw [e]
  rw [sum_extend_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [sum_extend_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by simp only [Matrix.submatrix_apply]; ring

theorem mulVec_extend_apply (J : Finset ι) (v : J → ℝ) (S : Matrix ι ι ℝ) (i : ι) :
    (S *ᵥ extend J v) i = ∑ l : J, v l * S i l := by
  simp only [Matrix.mulVec, dotProduct]
  rw [← sum_extend_mul J v (fun l => S i l)]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

end Static

end LTSmallExp.Local.Cluster
