import LTFixedRank.Basic.Price
import LTFixedRank.Analysis.FormDomain

/-!
# Solving `(-Δ - W + u²) w = g` from a gap decomposition

The form `a(w, v) = ⟪w, v⟫_u - ∫ W w v` on `H¹` is inverted when the eigenvalues of `-Δ - W`
below `-u²` are finitely many with known `L²`-orthonormal eigenfunctions `e_i` (eigenvalues
`-κ_i`, `κ_i > u²`) and the form is coercive on the `L²`-orthogonal complement of the `e_i`.
This is recorded in `GapData`; `GapData.solve g` is the unique weak solution, and
`‖solve g‖₂ ≤ M ‖g‖₂` whenever `M ≥ 1/(u² - c)` and `M ≥ 1/(κ_i - u²)` for all `i`, where
`a(w, w) ≥ (u² - c) ‖w‖₂²` on the complement.
-/

open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace LTFixedRank

/-- The form `a_u^W(w, v) = ⟪∇w, ∇v⟫ + u² ⟪w, v⟫ - ∫ W w v` of `-Δ - W + u²` on `H¹`. -/
def resForm (W : Plane → ℝ) (u : ℝ) : H1 →L[ℝ] H1 →L[ℝ] ℝ := innerU u - formV W

theorem resForm_apply (W : Plane → ℝ) (u : ℝ) (w v : H1) :
    resForm W u w v = innerU u w v - formV W w v := rfl

theorem resForm_comm (W : Plane → ℝ) (u : ℝ) (w v : H1) :
    resForm W u w v = resForm W u v w := by
  rw [resForm_apply, resForm_apply, innerU_comm, formV_comm]

/-- Spectral data below `-u²` for the form `resForm W u`. -/
structure GapData (W : Plane → ℝ) (u : ℝ) where
  /-- number of eigenvalues below `-u²` -/
  n : ℕ
  /-- eigenfunctions -/
  e : Fin n → H1
  /-- `κ i = k_i²`, the eigenvalue being `-κ i` -/
  κ : Fin n → ℝ
  ortho : Orthonormal ℝ fun i => toL2 (e i)
  eigen : ∀ i v, resForm W u (e i) v = (u ^ 2 - κ i) * ⟪toL2 (e i), toL2 v⟫
  above : ∀ i, u ^ 2 < κ i
  /-- the form is `≥ (u² - c) ‖·‖₂²` on the complement -/
  c : ℝ
  c_lt : c < u ^ 2
  compl : ∀ w : H1, (∀ i, ⟪toL2 (e i), toL2 w⟫ = 0) → (u ^ 2 - c) * ‖toL2 w‖ ^ 2 ≤ resForm W u w w
  /-- a Gårding inequality -/
  θ : ℝ
  θ_pos : 0 < θ
  C : ℝ
  garding : ∀ w : H1, θ * ‖grad w‖ ^ 2 - C * ‖toL2 w‖ ^ 2 ≤ resForm W u w w

namespace GapData

variable {W : Plane → ℝ} {u : ℝ} (D : GapData W u)

/-- `w` is `L²`-orthogonal to the eigenfunctions. -/
def IsPerp (w : H1) : Prop := ∀ i, ⟪toL2 (D.e i), toL2 w⟫ = 0

/-- Coercivity on the complement: `a(w, w) ≥ δ ‖w‖²`. -/
theorem exists_coercive : ∃ δ > 0, ∀ w, D.IsPerp w → δ * ‖w‖ ^ 2 ≤ resForm W u w w := by
  obtain ⟨m, hm⟩ : ∃ m, m = u ^ 2 - D.c := ⟨_, rfl⟩
  have hm0 : 0 < m := by have := D.c_lt; rw [hm]; linarith
  obtain ⟨C', hC'⟩ : ∃ C', C' = max D.C 0 := ⟨_, rfl⟩
  have hC'0 : 0 ≤ C' := hC' ▸ le_max_right _ _
  have hCle : D.C ≤ C' := hC' ▸ le_max_left _ _
  obtain ⟨t, ht⟩ : ∃ t, t = m / (2 * (C' + m)) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; positivity
  have htm : t * (C' + m) = m / 2 := by rw [ht]; field_simp
  have ht1 : t ≤ 1 / 2 := by nlinarith
  have hθ := D.θ_pos
  refine ⟨min (t * D.θ) (m / 2), lt_min (by positivity) (by positivity), fun w hw => ?_⟩
  have h1 := D.garding w
  have h2 := D.compl w hw
  rw [← hm] at h2
  rw [norm_sq_eq]
  have hG := sq_nonneg ‖grad w‖
  have hL := sq_nonneg ‖toL2 w‖
  generalize ‖grad w‖ ^ 2 = G at h1 hG ⊢
  generalize ‖toL2 w‖ ^ 2 = L at h1 h2 hL ⊢
  generalize resForm W u w w = R at h1 h2 ⊢
  have p1 := mul_le_mul_of_nonneg_left h1 ht0.le
  have p2 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 - t by linarith)
  have e3 : m / 2 ≤ (1 - t) * m - t * C' := by nlinarith
  have p3 := mul_le_mul_of_nonneg_right e3 hL
  have p4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCle hL) ht0.le
  have p5 := mul_le_mul_of_nonneg_right (min_le_left (t * D.θ) (m / 2)) hG
  have p6 := mul_le_mul_of_nonneg_right (min_le_right (t * D.θ) (m / 2)) hL
  rw [mul_add]
  linear_combination p5 + p6 + p3 + p4 + p1 + p2

/-- The `L²`-projection of `v` onto the complement. -/
def proj (v : H1) : H1 := v - ∑ i, ⟪toL2 (D.e i), toL2 v⟫ • D.e i

theorem inner_e_sum (j : Fin D.n) (a : Fin D.n → ℝ) :
    ⟪toL2 (D.e j), toL2 (∑ i, a i • D.e i)⟫ = a j := by
  rw [map_sum, inner_sum]
  simp_rw [map_smul, inner_smul_right]
  rw [Finset.sum_eq_single j]
  · have h := D.ortho.1 j
    simp only at h
    rw [real_inner_self_eq_norm_sq, h]; simp
  · intro i _ hij
    rw [D.ortho.2 hij.symm, mul_zero]
  · simp

theorem proj_perp (v : H1) : D.IsPerp (D.proj v) := by
  intro j
  rw [proj, map_sub, inner_sub_right, inner_e_sum, sub_self]

theorem proj_add (v : H1) : v = D.proj v + ∑ i, ⟪toL2 (D.e i), toL2 v⟫ • D.e i := by
  simp [proj]

theorem resForm_perp_e (i : Fin D.n) {w : H1} (hw : D.IsPerp w) :
    resForm W u w (D.e i) = 0 := by
  rw [resForm_comm, D.eigen, hw i, mul_zero]

theorem resForm_perp_sum {w : H1} (hw : D.IsPerp w) (a : Fin D.n → ℝ) :
    resForm W u w (∑ i, a i • D.e i) = 0 := by
  rw [map_sum]; simp_rw [map_smul, D.resForm_perp_e _ hw, smul_zero, Finset.sum_const_zero]

theorem resForm_sum_left (a : Fin D.n → ℝ) (v : H1) :
    resForm W u (∑ i, a i • D.e i) v = ∑ i, a i * ((u ^ 2 - D.κ i) * ⟪toL2 (D.e i), toL2 v⟫) := by
  rw [map_sum, sum_apply]
  simp_rw [map_smul, smul_apply, D.eigen, smul_eq_mul]

/-- `a(w, w) = a(p, p) + Σ (u² - κ_i) c_i²` for `w = p + Σ c_i e_i`. -/
theorem resForm_self_decomp (w : H1) :
    resForm W u w w = resForm W u (D.proj w) (D.proj w) +
      ∑ i, (u ^ 2 - D.κ i) * ⟪toL2 (D.e i), toL2 w⟫ ^ 2 := by
  set c : Fin D.n → ℝ := fun i => ⟪toL2 (D.e i), toL2 w⟫
  have hw := D.proj_add w
  have hp := D.proj_perp w
  have key : ∀ x y : H1, resForm W u (x + y) (x + y) =
      resForm W u x x + resForm W u x y + resForm W u y x + resForm W u y y := by
    intro x y; simp only [map_add, add_apply]; ring
  conv_lhs => rw [hw]
  rw [key, D.resForm_perp_sum hp, resForm_comm W u (∑ i, _ • D.e i) (D.proj w),
    D.resForm_perp_sum hp, D.resForm_sum_left]
  simp_rw [D.inner_e_sum]
  rw [add_zero, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Coefficients of the shift `λ_i = 2(κ_i - u²) + 1`. -/
def lam (i : Fin D.n) : ℝ := 2 * (D.κ i - u ^ 2) + 1

/-- The functional `w ↦ ⟪e_i, w⟫`. -/
def coef (i : Fin D.n) : H1 →L[ℝ] ℝ := ((innerSL ℝ (toL2 (D.e i))) : L2 →L[ℝ] ℝ).comp toL2

theorem coef_apply (i : Fin D.n) (w : H1) : D.coef i w = ⟪toL2 (D.e i), toL2 w⟫ := rfl

/-- The shifted form `a(w, v) + Σ λ_i ⟪e_i, w⟫ ⟪e_i, v⟫`, coercive on `H¹`. -/
def shift : H1 →L[ℝ] H1 →L[ℝ] ℝ :=
  resForm W u + ∑ i, D.lam i • (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (D.coef i) (D.coef i)

theorem shift_apply (w v : H1) : D.shift w v = resForm W u w v +
    ∑ i, D.lam i * (⟪toL2 (D.e i), toL2 w⟫ * ⟪toL2 (D.e i), toL2 v⟫) := by
  simp [shift, ContinuousLinearMap.bilinearComp_apply, coef_apply, sum_apply]

theorem isCoercive_shift : IsCoercive D.shift := by
  obtain ⟨δ, hδ, hcoer⟩ := D.exists_coercive
  set E : ℝ := ∑ i, ‖D.e i‖ ^ 2
  have hE : 0 ≤ E := Finset.sum_nonneg fun i _ => sq_nonneg _
  refine ⟨1 / (2 / δ + 2 * E + 1), by positivity, fun w => ?_⟩
  set c : Fin D.n → ℝ := fun i => ⟪toL2 (D.e i), toL2 w⟫
  set p := D.proj w
  have h1 : D.shift w w ≥ δ * ‖p‖ ^ 2 + ∑ i, c i ^ 2 := by
    rw [shift_apply, D.resForm_self_decomp]
    have := hcoer p (D.proj_perp w)
    have h2 : ∑ i, (u ^ 2 - D.κ i) * c i ^ 2 + ∑ i, D.lam i * (c i * c i) =
        ∑ i, (D.κ i - u ^ 2 + 1) * c i ^ 2 := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
      simp only [lam]; ring
    have h3 : ∑ i, c i ^ 2 ≤ ∑ i, (D.κ i - u ^ 2 + 1) * c i ^ 2 :=
      Finset.sum_le_sum fun i _ => by
        have := D.above i; nlinarith [sq_nonneg (c i)]
    simp only [c] at h2 h3 ⊢
    linarith
  have hS : ‖∑ i, c i • D.e i‖ ^ 2 ≤ (∑ i, c i ^ 2) * E := by
    have h1 : ‖∑ i, c i • D.e i‖ ≤ ∑ i, |c i| * ‖D.e i‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      simp_rw [norm_smul, Real.norm_eq_abs]
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |c i|) fun i => ‖D.e i‖
    simp only [sq_abs] at h2
    calc ‖∑ i, c i • D.e i‖ ^ 2 ≤ (∑ i, |c i| * ‖D.e i‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ _ := h2
  have hw : ‖w‖ ^ 2 ≤ 2 * ‖p‖ ^ 2 + 2 * ‖∑ i, c i • D.e i‖ ^ 2 := by
    have := D.proj_add w
    have h := norm_add_le p (∑ i, c i • D.e i)
    rw [← this] at h
    have h2 := pow_le_pow_left₀ (norm_nonneg w) h 2
    nlinarith [sq_nonneg (‖p‖ - ‖∑ i, c i • D.e i‖)]
  have hsum := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (c i)
  rw [mul_assoc, ← sq]
  have hK : ‖w‖ ^ 2 ≤ (2 / δ + 2 * E + 1) * (δ * ‖p‖ ^ 2 + ∑ i, c i ^ 2) := by
    have e1 : (2 / δ + 2 * E + 1) * (δ * ‖p‖ ^ 2 + ∑ i, c i ^ 2) =
        2 * ‖p‖ ^ 2 + 2 * ((∑ i, c i ^ 2) * E) + (2 / δ * ∑ i, c i ^ 2 +
          2 * E * δ * ‖p‖ ^ 2 + δ * ‖p‖ ^ 2 + ∑ i, c i ^ 2) := by
      field_simp; ring
    have e2 : 0 ≤ 2 / δ * ∑ i, c i ^ 2 + 2 * E * δ * ‖p‖ ^ 2 + δ * ‖p‖ ^ 2 + ∑ i, c i ^ 2 := by
      positivity
    rw [e1]; linarith
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 / δ + 2 * E + 1 by positivity)
  linarith

/-- The source functional `v ↦ ⟪g, v⟫`. -/
def src (g : L2) : H1 →L[ℝ] ℝ := ((innerSL ℝ g : L2 →L[ℝ] ℝ).comp toL2)

/-- The solution of the shifted problem. -/
def solveShift (g : L2) : H1 :=
  D.isCoercive_shift.continuousLinearEquivOfBilin.symm
    ((InnerProductSpace.toDual ℝ H1).symm (src g))

theorem solveShift_spec (g : L2) (v : H1) : D.shift (D.solveShift g) v = ⟪g, toL2 v⟫ := by
  rw [← IsCoercive.continuousLinearEquivOfBilin_apply D.isCoercive_shift, solveShift,
    ContinuousLinearEquiv.apply_symm_apply, InnerProductSpace.toDual_symm_apply]
  rfl

/-- The weak solution of `(-Δ - W + u²) w = g`. -/
def solve (g : L2) : H1 :=
  D.solveShift g + ∑ i, (D.lam i * ⟪toL2 (D.e i), toL2 (D.solveShift g)⟫ /
    (u ^ 2 - D.κ i)) • D.e i

theorem solve_spec (g : L2) (v : H1) : resForm W u (D.solve g) v = ⟪g, toL2 v⟫ := by
  have hne : ∀ i, u ^ 2 - D.κ i ≠ 0 := fun i => by have := D.above i; linarith
  have h0 := D.solveShift_spec g v
  rw [shift_apply] at h0
  rw [solve, map_add, add_apply, D.resForm_sum_left]
  have : ∀ i, D.lam i * ⟪toL2 (D.e i), toL2 (D.solveShift g)⟫ / (u ^ 2 - D.κ i) *
      ((u ^ 2 - D.κ i) * ⟪toL2 (D.e i), toL2 v⟫) =
      D.lam i * (⟪toL2 (D.e i), toL2 (D.solveShift g)⟫ * ⟪toL2 (D.e i), toL2 v⟫) :=
    fun i => by field_simp [hne i]
  simp_rw [this]
  linarith

include D in
theorem eq_zero_of_forall {w : H1} (hw : ∀ v, resForm W u w v = 0) : w = 0 := by
  have hp : D.IsPerp w := by
    intro i
    have h := hw (D.e i)
    rw [resForm_comm, D.eigen] at h
    have : u ^ 2 - D.κ i ≠ 0 := by have := D.above i; linarith
    exact (mul_eq_zero.1 h).resolve_left this
  obtain ⟨δ, hδ, h⟩ := D.exists_coercive
  have := h w hp
  rw [hw w] at this
  have : ‖w‖ ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
  simpa using this

theorem solve_unique (g : L2) {w : H1} (hw : ∀ v, resForm W u w v = ⟪g, toL2 v⟫) :
    w = D.solve g := by
  have : w - D.solve g = 0 := D.eq_zero_of_forall fun v => by
    rw [map_sub, sub_apply, hw, solve_spec, sub_self]
  exact sub_eq_zero.1 this

theorem solve_add (g h : L2) : D.solve (g + h) = D.solve g + D.solve h :=
  (D.solve_unique _ fun v => by
    rw [map_add, add_apply, solve_spec, solve_spec, inner_add_left]).symm

theorem solve_smul (a : ℝ) (g : L2) : D.solve (a • g) = a • D.solve g :=
  (D.solve_unique _ fun v => by
    rw [map_smul, smul_apply, solve_spec, inner_smul_left, smul_eq_mul]
    simp).symm

/-- The `L²` bound `‖solve g‖₂ ≤ M ‖g‖₂`. -/
theorem norm_solve_le {M : ℝ} (hc : 1 / (u ^ 2 - D.c) ≤ M) (hκ : ∀ i, 1 / (D.κ i - u ^ 2) ≤ M)
    (g : L2) : ‖toL2 (D.solve g)‖ ≤ M * ‖g‖ := by
  have hm : 0 < u ^ 2 - D.c := by have := D.c_lt; linarith
  have hM : 0 ≤ M := le_trans (by positivity) hc
  have hne : ∀ i, u ^ 2 - D.κ i ≠ 0 := fun i => by have := D.above i; linarith
  set s := D.solve g
  set a : Fin D.n → ℝ := fun i => ⟪toL2 (D.e i), g⟫
  set P : L2 := ∑ i, a i • toL2 (D.e i)
  set wp : H1 := D.proj s
  have hwp : ∀ i, ⟪toL2 (D.e i), toL2 wp⟫ = 0 := D.proj_perp s
  -- coefficients of the solution
  have hcoef : ∀ i, ⟪toL2 (D.e i), toL2 s⟫ = a i / (u ^ 2 - D.κ i) := by
    intro i
    have h := D.solve_spec g (D.e i)
    rw [resForm_comm, D.eigen] at h
    rw [eq_div_iff (hne i), mul_comm, h, real_inner_comm]
  set b : Fin D.n → ℝ := fun i => a i / (u ^ 2 - D.κ i)
  have hsplit : toL2 s = ∑ i, b i • toL2 (D.e i) + toL2 wp := by
    have := congrArg toL2 (D.proj_add s)
    rw [this, map_add, map_sum, add_comm]
    simp_rw [map_smul, hcoef]
    rfl
  have hsumsq : ∀ c : Fin D.n → ℝ, ‖∑ i, c i • toL2 (D.e i)‖ ^ 2 = ∑ i, c i ^ 2 := by
    intro c
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_smul_left, inner_sum, inner_smul_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · have h := D.ortho.1 i
      simp only at h
      rw [real_inner_self_eq_norm_sq, h]; simp [sq]
    · intro j _ hji; rw [D.ortho.2 hji.symm]; simp
    · simp
  have hperpsum : ∀ c : Fin D.n → ℝ, ⟪∑ i, c i • toL2 (D.e i), toL2 wp⟫ = 0 := by
    intro c
    rw [sum_inner]; simp_rw [inner_smul_left, hwp]; simp
  have hgP : ⟪g - P, P⟫ = 0 := by
    rw [inner_sub_left]
    have h1 : ⟪g, P⟫ = ∑ i, a i ^ 2 := by
      rw [inner_sum]; simp only [inner_smul_right]
      refine Finset.sum_congr rfl fun i _ => by simp only [a]; rw [real_inner_comm]; ring
    have h2 : ⟪P, P⟫ = ∑ i, a i ^ 2 := by rw [real_inner_self_eq_norm_sq, hsumsq]
    rw [h1, h2, sub_self]
  have hpyth : ‖g‖ ^ 2 = ∑ i, a i ^ 2 + ‖g - P‖ ^ 2 := by
    have : g = P + (g - P) := by abel
    conv_lhs => rw [this]
    rw [← hsumsq a, norm_add_sq_real, real_inner_comm, hgP]; ring
  have hwp_bd : ‖toL2 wp‖ ≤ M * ‖g - P‖ := by
    have h1 := D.compl wp hwp
    have h2 : resForm W u wp wp = ⟪g - P, toL2 wp⟫ := by
      have e := D.proj_add s
      have h3 : resForm W u s wp = resForm W u wp wp := by
        conv_lhs => rw [e]
        rw [map_add, add_apply, D.resForm_sum_left]
        simp_rw [hwp, mul_zero, Finset.sum_const_zero, add_zero]
        rfl
      rw [← h3, D.solve_spec, inner_sub_left, hperpsum, sub_zero]
    rw [h2] at h1
    have h3 := real_inner_le_norm (g - P) (toL2 wp)
    rcases eq_or_lt_of_le (norm_nonneg (toL2 wp)) with h0 | hpos
    · rw [← h0]; positivity
    · have : (u ^ 2 - D.c) * ‖toL2 wp‖ ≤ ‖g - P‖ := by nlinarith
      calc ‖toL2 wp‖ ≤ ‖g - P‖ / (u ^ 2 - D.c) := by rw [le_div_iff₀ hm]; linarith
        _ = 1 / (u ^ 2 - D.c) * ‖g - P‖ := by ring
        _ ≤ M * ‖g - P‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
  have hb : ∀ i, b i ^ 2 ≤ M ^ 2 * a i ^ 2 := by
    intro i
    have hk : 0 < D.κ i - u ^ 2 := by have := D.above i; linarith
    have h1 : |1 / (u ^ 2 - D.κ i)| ≤ M := by
      rw [show u ^ 2 - D.κ i = -(D.κ i - u ^ 2) by ring, one_div, inv_neg, abs_neg,
        abs_of_pos (inv_pos.2 hk), ← one_div]
      exact hκ i
    have : b i = 1 / (u ^ 2 - D.κ i) * a i := by simp only [b]; ring
    rw [this, mul_pow, ← sq_abs (1 / _)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h1 2) (sq_nonneg _)
  have hnorm : ‖toL2 s‖ ^ 2 ≤ (M * ‖g‖) ^ 2 := by
    rw [hsplit, norm_add_sq_real, hperpsum, hsumsq, mul_pow, hpyth]
    have h1 : ∑ i, b i ^ 2 ≤ M ^ 2 * ∑ i, a i ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => hb i
    have h2 : ‖toL2 wp‖ ^ 2 ≤ M ^ 2 * ‖g - P‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hwp_bd 2
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hnorm

/-- The solution operator `g ↦ solve g`, as a bounded operator `L² → H¹`. -/
def solveLM : L2 →ₗ[ℝ] H1 where
  toFun := D.solve
  map_add' := D.solve_add
  map_smul' := D.solve_smul

/-- The resolvent `g ↦ toL2 (solve g)` on `L²`, with the bound `M`. -/
def resOp {M : ℝ} (hc : 1 / (u ^ 2 - D.c) ≤ M) (hκ : ∀ i, 1 / (D.κ i - u ^ 2) ≤ M) :
    L2 →L[ℝ] L2 :=
  LinearMap.mkContinuous ((toL2 : H1 →L[ℝ] L2).toLinearMap.comp D.solveLM) M
    (fun g => D.norm_solve_le hc hκ g)

theorem resOp_apply {M : ℝ} (hc : 1 / (u ^ 2 - D.c) ≤ M) (hκ : ∀ i, 1 / (D.κ i - u ^ 2) ≤ M)
    (g : L2) : D.resOp hc hκ g = toL2 (D.solve g) := rfl

theorem norm_resOp_le {M : ℝ} (hc : 1 / (u ^ 2 - D.c) ≤ M) (hκ : ∀ i, 1 / (D.κ i - u ^ 2) ≤ M) :
    ‖D.resOp hc hκ‖ ≤ M :=
  LinearMap.mkContinuous_norm_le _ (le_trans (by have := D.c_lt; positivity) hc) _

end GapData

end LTFixedRank
