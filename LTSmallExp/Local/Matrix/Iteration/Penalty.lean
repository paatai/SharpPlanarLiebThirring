import LTSmallExp.Local.Matrix.Defs

/-!
# The capped cost of a penalty

Two facts about `penCost g n b Z x B k₀ = Π` used by the spatial iteration: `Π = 0` for `B = 0`,
and `Π ≥ 0` for a positive semidefinite `B`. Both rest on `N_Z(k) = posDim (B_Z(k)) ⊤` for
`k > 0` (`posDim_top_eq_negCount`, from `le_negCount_iff_posSpace`): the penalty
`2g Σ B_ij w_i ⊗ w_j` has nonnegative form, so it can only shrink positive spaces.
-/

open MeasureTheory Matrix
open scoped RealInnerProductSpace

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (L2 bsMul negCount)
open LTFixedRank.Exps (r)

/-- `N_X(k)` is the largest dimension of a positive space of `B_X(k)`. -/
theorem posDim_top_eq_negCount {γ : ℝ} (hγ : 0 < γ) {X : Plane → ℝ} (hX : Admissible γ X)
    {k : ℝ} (hk : 0 < k) : posDim (bsMul X k) ⊤ = negCount X k := by
  apply le_antisymm
  · exact iSup₂_le fun E _ => iSup_le fun hE => finrank_le_negCount hγ hX hk hE
  · refine ENat.forall_natCast_le_iff_le.1 fun j hj => ?_
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · simp
    · obtain ⟨E, hE, hpos⟩ := (le_negCount_iff_posSpace hγ hX hk hj1).1 hj
      exact le_iSup₂_of_le E le_top (le_iSup_of_le hpos (by rw [hE]))

theorem penalty_zero (g : ℝ) {ι : Type*} [Fintype ι] (w : ι → L2) :
    penalty g (0 : Matrix ι ι ℝ) w = 0 := by
  simp [penalty]

/-- The form of the penalty: `⟪(2g Σ P_ij w_i ⊗ w_j) f, f⟫ = 2g aᵀ P a` with `a_i = ⟪w_i, f⟫`. -/
theorem penalty_form_eq (g : ℝ) {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ) (w : ι → L2)
    (f : L2) :
    ⟪penalty g P w f, f⟫ = 2 * g * ((fun i => ⟪w i, f⟫) ⬝ᵥ (P *ᵥ fun i => ⟪w i, f⟫)) := by
  simp [penalty, real_inner_smul_left, sum_inner, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem penalty_form_nonneg {g : ℝ} (hg : 0 ≤ g) {ι : Type*} [Fintype ι] {P : Matrix ι ι ℝ}
    (hP : P.PosSemidef) (w : ι → L2) (f : L2) : 0 ≤ ⟪penalty g P w f, f⟫ := by
  rw [penalty_form_eq]
  have := hP.dotProduct_mulVec_nonneg fun i => ⟪w i, f⟫
  rw [star_trivial] at this
  exact mul_nonneg (mul_nonneg two_pos.le hg) this

/-- A positive semidefinite penalty can only lower the largest dimension of a positive space. -/
theorem posDim_sub_penalty_le {T : L2 →L[ℝ] L2} {g : ℝ} (hg : 0 ≤ g) {ι : Type*} [Fintype ι]
    {P : Matrix ι ι ℝ} (hP : P.PosSemidef) (w : ι → L2) (W : Submodule ℝ L2) :
    posDim (T - penalty g P w) W ≤ posDim T W := by
  refine iSup₂_le fun E hEW => iSup_le fun hE => ?_
  refine le_iSup₂_of_le E hEW (le_iSup_of_le (fun u hu hu0 => ?_) le_rfl)
  have h1 := hE u hu hu0
  have h2 := penalty_form_nonneg hg hP w u
  rw [show (T - penalty g P w) u = T u - penalty g P w u from rfl, inner_sub_left] at h1
  linarith

variable {m : ℕ}

/-- `Π = 0` for the zero penalty. -/
theorem penCost_zero {g ν b csep : ℝ} {n : ℕ} {Cs : (Plane → ℝ) → ℝ} {lam ε : ℝ}
    {Z : Plane → ℝ} {x : Fin m → Plane} (hg : 0 < g) (H : Hyp g ν b csep n Cs lam ε Z m x)
    (k₀ : ℝ) : penCost g n b Z x 0 k₀ = 0 := by
  rw [penCost, dkr]
  refine (setIntegral_congr_fun measurableSet_Ioc fun k hk => ?_).trans (integral_zero _ _)
  rw [penalty_zero, sub_zero, posDim_top_eq_negCount hg H.local_problem.admissible hk.1,
    capCount, sub_self, zero_mul]

/-- `Π ≥ 0` for a positive semidefinite penalty. -/
theorem penCost_nonneg {g ν b csep : ℝ} {n : ℕ} {Cs : (Plane → ℝ) → ℝ} {lam ε : ℝ}
    {Z : Plane → ℝ} {x : Fin m → Plane} (hg : 0 < g) (H : Hyp g ν b csep n Cs lam ε Z m x)
    {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.PosSemidef) (k₀ : ℝ) : 0 ≤ penCost g n b Z x B k₀ := by
  rw [penCost, dkr]
  refine setIntegral_nonneg measurableSet_Ioc fun k hk => ?_
  have hle : min (n : ℕ∞) (posDim (bsMul Z k - penalty g B (chargeVec g b Z x)) ⊤) ≤
      capCount (n : ℕ∞) Z k := by
    rw [capCount, ← posDim_top_eq_negCount hg H.local_problem.admissible hk.1]
    exact min_le_min_left _ (posDim_sub_penalty_le hg.le hB _ _)
  have hfin : capCount (n : ℕ∞) Z k ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top n) (min_le_left _ _)
  have h1 : (0 : ℝ) ≤ ((capCount (n : ℕ∞) Z k).toNat : ℝ) -
      ((min (n : ℕ∞) (posDim (bsMul Z k - penalty g B (chargeVec g b Z x)) ⊤)).toNat : ℝ) := by
    rw [sub_nonneg]
    exact_mod_cast ENat.toNat_le_toNat hle hfin
  have h2 : 0 ≤ r g * k ^ (r g - 1) :=
    mul_nonneg (by rw [LTFixedRank.Exps.r]; positivity) (Real.rpow_nonneg hk.1.le _)
  exact mul_nonneg h1 h2

end LTSmallExp.Local
