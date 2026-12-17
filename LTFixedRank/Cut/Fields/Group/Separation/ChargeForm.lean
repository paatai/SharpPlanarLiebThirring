import LTFixedRank.Selection.Cells.Operators
import LTFixedRank.Analysis.Kernels

/-!
# The charge matrix of a positive operator with small neutral part

Paper, Section 4.2 (separation paragraph): if a positive operator `T` with `‖T‖ ≤ C` has
`λ_d(T) > λ > η` and its form is at most `η ‖f‖²` on the orthogonal complement of an orthonormal
family `w_1, …, w_d`, then the charge matrix `⟪T w_i, w_k⟫` is at least
`λ - Cη/(λ - η)` (`charge_form_lower`). A two-by-two minor then bounds a mixed entry
(`mixed_le_of_form`).
-/

open scoped RealInnerProductSpace

noncomputable section

namespace LTFixedRank

namespace Separation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem charge_form_lower {T : H →L[ℝ] H} (hT : T.IsPositive) {C : ℝ} (hC : ‖T‖ ≤ C)
    {d : ℕ} {w : Fin d → H} (hw : Orthonormal ℝ w) {η l : ℝ} (hη : 0 ≤ η) (hηl : η < l)
    (hneut : ∀ f, (∀ i, ⟪w i, f⟫ = 0) → ⟪T f, f⟫ ≤ η * ‖f‖ ^ 2)
    (hl : l < eig T d) (c : Fin d → ℝ) :
    (l - C * η / (l - η)) * ∑ i, c i ^ 2 ≤ ⟪T (∑ i, c i • w i), ∑ i, c i • w i⟫ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have hne : ∃ V : Submodule ℝ H, Module.finrank ℝ V = d := by
    by_contra h
    rw [eig_of_not_exists h] at hl
    exact absurd (hη.trans_lt hηl) (not_lt.2 (le_of_lt hl))
  obtain ⟨V, hV, hlV⟩ := Cells.exists_minRayleigh_gt hl hne
  have hVge : ∀ x ∈ V, l * ‖x‖ ^ 2 ≤ ⟪T x, x⟫ := fun x hx => by
    rcases eq_or_ne x 0 with rfl | h0
    · simp
    exact le_inner_of_le_rayleigh h0 (hlV.le.trans (minRayleigh_le hx h0))
  have hVfin : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  -- the coefficient map on `V` is injective, hence onto
  let coef : V →ₗ[ℝ] (Fin d → ℝ) :=
    (LinearMap.pi fun i => (innerSL ℝ (w i) : H →L[ℝ] ℝ).toLinearMap).comp V.subtype
  have hcoef : ∀ x : V, coef x = fun i => ⟪w i, (x : H)⟫ := fun x => by
    ext i; simp [coef]
  have hinj : Function.Injective coef := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    have h0 : ∀ i, ⟪w i, (x : H)⟫ = 0 := fun i => by
      have := congrFun hx i; rw [hcoef] at this; simpa using this
    have h1 := hVge x x.2
    have h2 := hneut x h0
    have : ‖(x : H)‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖(x : H)‖]
    have : (x : H) = 0 := norm_eq_zero.1 (by nlinarith [norm_nonneg (x : H)])
    exact Subtype.ext this
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [hV, Module.finrank_fin_fun])).1 hinj
  obtain ⟨x, hx⟩ := hsurj c
  set u := ∑ i, c i • w i
  set g := (x : H) - u
  have hwu : ∀ i, ⟪w i, u⟫ = c i := fun i => hw.inner_right_fintype c i
  have hwg : ∀ i, ⟪w i, g⟫ = 0 := fun i => by
    have := congrFun hx i
    rw [hcoef] at this
    simp only [g, inner_sub_right, hwu, this, sub_self]
  have hu2 : ‖u‖ ^ 2 = ∑ i, c i ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, show ⟪u, u⟫ = ⟪∑ i, c i • w i, u⟫ from rfl, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_left, hwu, RCLike.conj_to_real, sq]
  have hug : ⟪u, g⟫ = 0 := by
    simp only [u, sum_inner, inner_smul_left, hwg, mul_zero, Finset.sum_const_zero]
  have hxsplit : (x : H) = u + g := by simp [g]
  have hnorm : ‖(x : H)‖ ^ 2 = ‖u‖ ^ 2 + ‖g‖ ^ 2 := by
    rw [hxsplit, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    have hgu : ⟪g, u⟫ = 0 := by rw [real_inner_comm]; exact hug
    rw [inner_add_left, inner_add_right, inner_add_right, hug, hgu]
    ring
  have hsym : ⟪T g, u⟫ = ⟪T u, g⟫ := by
    have := hT.isSymmetric g u
    simp only [ContinuousLinearMap.coe_coe] at this
    rw [this, real_inner_comm]
  have hexp : ⟪T (x : H), (x : H)⟫ = ⟪T u, u⟫ + 2 * ⟪T u, g⟫ + ⟪T g, g⟫ := by
    rw [hxsplit, map_add, inner_add_left, inner_add_right, inner_add_right, hsym]
    ring
  set U := ‖u‖ ^ 2
  set G := ‖g‖ ^ 2
  set A := ⟪T u, u⟫
  set Bg := ⟪T g, g⟫
  set X := ⟪T u, g⟫
  have hA0 : 0 ≤ A := by
    have := hT.re_inner_nonneg_left u; simpa [A] using this
  have hB0 : 0 ≤ Bg := by
    have := hT.re_inner_nonneg_left g; simpa [Bg] using this
  have hAC : A ≤ C * U := (inner_le_norm_mul_sq T u).trans
    (mul_le_mul_of_nonneg_right hC (sq_nonneg _))
  have hBη : Bg ≤ η * G := hneut g hwg
  have hX2 : X ^ 2 ≤ A * Bg := by
    have h := hT.inner_sq_le u g
    have e1 : ⟪u, T g⟫ = X := by rw [real_inner_comm, hsym]
    have e2 : ⟪u, T u⟫ = A := real_inner_comm _ _
    have e3 : ⟪g, T g⟫ = Bg := real_inner_comm _ _
    rw [e1, e2, e3] at h; exact h
  have hU0 : 0 ≤ U := sq_nonneg _
  have hG0 : 0 ≤ G := sq_nonneg _
  have hC0 : 0 ≤ C := (norm_nonneg T).trans hC
  set δ := l - η
  have hδ : 0 < δ := by simp only [δ]; linarith
  have hK : X ^ 2 ≤ C * η * U * G := by
    calc X ^ 2 ≤ A * Bg := hX2
      _ ≤ (C * U) * (η * G) := mul_le_mul hAC hBη hB0 (by positivity)
      _ = C * η * U * G := by ring
  have h2X : 2 * δ * X ≤ δ ^ 2 * G + C * η * U := by
    by_contra hcon
    push Not at hcon
    have h0 : 0 ≤ δ ^ 2 * G + C * η * U := by positivity
    have h1 : (δ ^ 2 * G + C * η * U) ^ 2 < (2 * δ * X) ^ 2 := by
      exact pow_lt_pow_left₀ hcon h0 two_ne_zero
    nlinarith [sq_nonneg (δ ^ 2 * G - C * η * U)]
  have hmain := hVge x x.2
  rw [hnorm, hexp] at hmain
  rw [← hu2]
  have : (l - C * η / δ) * U = l * U - C * η * U / δ := by ring
  rw [this]
  have h3 : C * η * U / δ ≥ C * η * U / δ := le_rfl
  have h4 : 2 * X ≤ δ * G + C * η * U / δ := by
    rw [div_eq_mul_inv]
    have := mul_le_mul_of_nonneg_left h2X (inv_nonneg.2 hδ.le)
    have e1 : δ⁻¹ * (2 * δ * X) = 2 * X := by field_simp
    have e2 : δ⁻¹ * (δ ^ 2 * G + C * η * U) = δ * G + C * η * U * δ⁻¹ := by field_simp
    linarith
  simp only [δ] at h4 ⊢
  nlinarith

/-- A two-by-two minor: if `α² a + 2αβ x + β² b ≥ κ (α² + β²)` for all `α, β`, then
`x ≤ √((a - κ)(b - κ))`. -/
theorem mixed_le_of_form {a b x κ : ℝ}
    (h : ∀ α β : ℝ, κ * (α ^ 2 + β ^ 2) ≤ α ^ 2 * a + 2 * α * β * x + β ^ 2 * b) :
    x ≤ √((a - κ) * (b - κ)) := by
  have ha : 0 ≤ a - κ := by have := h 1 0; nlinarith
  have hb : 0 ≤ b - κ := by have := h 0 1; nlinarith
  have hx2 : x ^ 2 ≤ (a - κ) * (b - κ) := by
    rcases eq_or_lt_of_le ha with ha0 | ha0
    · -- `a = κ`: then `x = 0`
      have hx0 : x = 0 := by
        by_contra hx
        have h1 := h (-(b - κ + 1) / x) 1
        have e1 : 2 * (-(b - κ + 1) / x) * 1 * x = -2 * (b - κ + 1) := by field_simp
        have e2 : (-(b - κ + 1) / x) ^ 2 * a = (-(b - κ + 1) / x) ^ 2 * κ := by
          rw [show a = κ by linarith]
        rw [e1, e2] at h1
        nlinarith
      rw [hx0, ← ha0]; simp
    · have h1 := h (-x) (a - κ)
      have e : (-x) ^ 2 * a + 2 * (-x) * (a - κ) * x + (a - κ) ^ 2 * b -
          κ * ((-x) ^ 2 + (a - κ) ^ 2) = (a - κ) * ((a - κ) * (b - κ) - x ^ 2) := by ring
      have h2 : 0 ≤ (a - κ) * ((a - κ) * (b - κ) - x ^ 2) := by linarith
      exact sub_nonneg.1 ((mul_nonneg_iff_of_pos_left ha0).1 h2)
  calc x ≤ |x| := le_abs_self x
    _ = √(x ^ 2) := (Real.sqrt_sq_eq_abs x).symm
    _ ≤ √((a - κ) * (b - κ)) := Real.sqrt_le_sqrt hx2

end Separation

end LTFixedRank
