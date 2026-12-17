import LTSmallExp.Comparison.Reduction.BandFormsDefs

/-!
# The gaps of the band form: multiplication operators and the free resolvent

Elementary facts used for `RealformGapsStatement`: multiplication on `L²` by a bounded
measurable function, the weak formulation, symmetry and positivity of the free resolvent
`G = (-Δ + k²)⁻¹`, the Cauchy–Schwarz inequality for the form `⟪u, G v⟫`, and the affine
change of variables `y ↦ l • y - b` in integrals over the plane.
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace LTSmallExp.Comparison.BandGaps

open LTFixedRank (L2 H1 toL2 innerU formV freeKernel)

/-! ### Multiplication operators -/

section Mul

variable {T T' : Plane → ℝ} {b b' : ℝ}

theorem bddMulL2_eq (hTm : Measurable T) (hTb : ∀ y, |T y| ≤ b) :
    bddMulL2 T = LTFixedRank.mulL2 T hTm hTb := by
  have h : Measurable T ∧ ∃ b : ℝ, ∀ y, |T y| ≤ b := ⟨hTm, b, hTb⟩
  ext1 f
  refine Lp.ext ?_
  rw [bddMulL2, dite_eq_left_of_eq_true (eq_true h)]
  filter_upwards [LTFixedRank.coeFn_mulL2 h.1 h.2.choose_spec f,
    LTFixedRank.coeFn_mulL2 hTm hTb f] with y h1 h2
  rw [h1, h2]

theorem coeFn_bddMulL2 (hTm : Measurable T) (hTb : ∀ y, |T y| ≤ b) (f : L2) :
    (bddMulL2 T f : Plane → ℝ) =ᵐ[volume] fun y => T y * f y := by
  rw [bddMulL2_eq hTm hTb]
  exact LTFixedRank.coeFn_mulL2 hTm hTb f

theorem inner_L2 (u v : L2) : ⟪u, v⟫_ℝ = ∫ y, u y * v y :=
  LTFixedRank.Repulsive.inner_L2_eq u v

theorem inner_bddMulL2_left (hTm : Measurable T) (hTb : ∀ y, |T y| ≤ b) (u v : L2) :
    ⟪bddMulL2 T u, v⟫_ℝ = ∫ y, T y * u y * v y := by
  rw [inner_L2]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_bddMulL2 hTm hTb u] with y hy
  rw [hy]

theorem inner_bddMulL2_comm (hTm : Measurable T) (hTb : ∀ y, |T y| ≤ b) (u v : L2) :
    ⟪bddMulL2 T u, v⟫_ℝ = ⟪u, bddMulL2 T v⟫_ℝ := by
  rw [inner_bddMulL2_left hTm hTb, real_inner_comm, inner_bddMulL2_left hTm hTb]
  exact integral_congr_ae (Eventually.of_forall fun y => by ring)

theorem nonneg_of_abs_le (hTb : ∀ y, |T y| ≤ b) : 0 ≤ b :=
  (abs_nonneg _).trans (hTb 0)

theorem abs_mul_le (hTb : ∀ y, |T y| ≤ b) (hT'b : ∀ y, |T' y| ≤ b') (y : Plane) :
    |T y * T' y| ≤ b * b' := by
  rw [abs_mul]
  exact mul_le_mul (hTb y) (hT'b y) (abs_nonneg _) (nonneg_of_abs_le hTb)

theorem bddMulL2_bddMulL2 (hTm : Measurable T) (hTb : ∀ y, |T y| ≤ b) (hT'm : Measurable T')
    (hT'b : ∀ y, |T' y| ≤ b') (f : L2) :
    bddMulL2 T (bddMulL2 T' f) = bddMulL2 (fun y => T y * T' y) f := by
  have hm : Measurable fun y => T y * T' y := hTm.mul hT'm
  refine Lp.ext ?_
  filter_upwards [coeFn_bddMulL2 hTm hTb (bddMulL2 T' f), coeFn_bddMulL2 hT'm hT'b f,
    coeFn_bddMulL2 hm (abs_mul_le hTb hT'b) f] with y h1 h2 h3
  rw [h1, h2, h3, mul_assoc]

theorem bddMulL2_congr (hT : ∀ y, T y = T' y) : bddMulL2 T = bddMulL2 T' := by
  rw [show T = T' from funext hT]

theorem bddMulL2_one_sub (hTm : Measurable T) (hTb : ∀ y, |T y| ≤ b) (f : L2) :
    bddMulL2 (fun y => 1 - T y) f = f - bddMulL2 T f := by
  have hb1 : ∀ y, |1 - T y| ≤ 1 + b := fun y =>
    (abs_sub _ _).trans (by rw [abs_one]; linarith [hTb y])
  have hm : Measurable fun y => 1 - T y := measurable_const.sub hTm
  refine Lp.ext ?_
  filter_upwards [coeFn_bddMulL2 hm hb1 f, coeFn_bddMulL2 hTm hTb f,
    Lp.coeFn_sub f (bddMulL2 T f)] with y h1 h2 h3
  rw [h1, h3, Pi.sub_apply, h2]
  ring

theorem abs_sqrt_le {W : Plane → ℝ} {B : ℝ} (hWB : ∀ y, W y ≤ B) (y : Plane) :
    |Real.sqrt (W y)| ≤ Real.sqrt B := by
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (hWB y)

theorem measurable_sqrt {W : Plane → ℝ} (hW : Measurable W) :
    Measurable fun y => Real.sqrt (W y) :=
  Real.continuous_sqrt.measurable.comp hW

theorem inner_bddMulL2_sqrt_sq {W : Plane → ℝ} {B : ℝ} (hWm : Measurable W)
    (hW0 : ∀ y, 0 ≤ W y) (hWB : ∀ y, W y ≤ B) (u : L2) :
    ⟪bddMulL2 W u, u⟫_ℝ =
      ⟪bddMulL2 (fun y => Real.sqrt (W y)) u, bddMulL2 (fun y => Real.sqrt (W y)) u⟫_ℝ := by
  have hWb : ∀ y, |W y| ≤ B := fun y => by rw [abs_of_nonneg (hW0 y)]; exact hWB y
  rw [← inner_bddMulL2_comm (measurable_sqrt hWm) (abs_sqrt_le hWB),
    bddMulL2_bddMulL2 (measurable_sqrt hWm) (abs_sqrt_le hWB) (measurable_sqrt hWm)
      (abs_sqrt_le hWB)]
  rw [bddMulL2_congr (T := W) (T' := fun y => Real.sqrt (W y) * Real.sqrt (W y))
    fun y => (Real.mul_self_sqrt (hW0 y)).symm]

theorem inner_bddMulL2_self_nonneg {W : Plane → ℝ} {B : ℝ} (hWm : Measurable W)
    (hW0 : ∀ y, 0 ≤ W y) (hWB : ∀ y, W y ≤ B) (u : L2) : 0 ≤ ⟪bddMulL2 W u, u⟫_ℝ := by
  rw [inner_bddMulL2_sqrt_sq hWm hW0 hWB]
  exact real_inner_self_nonneg

theorem inner_bddMulL2_self_le {W : Plane → ℝ} {B : ℝ} (hWm : Measurable W)
    (hW0 : ∀ y, 0 ≤ W y) (hWB : ∀ y, W y ≤ B) (u : L2) :
    ⟪bddMulL2 W u, u⟫_ℝ ≤ B * ‖u‖ ^ 2 := by
  have hWb : ∀ y, |W y| ≤ B := fun y => by rw [abs_of_nonneg (hW0 y)]; exact hWB y
  have hB : 0 ≤ B := nonneg_of_abs_le hWb
  have h1 : ⟪bddMulL2 W u, u⟫_ℝ = ∫ y, W y * u y ^ 2 := by
    rw [inner_bddMulL2_left hWm hWb]
    exact integral_congr_ae (Eventually.of_forall fun y => by ring)
  have h2 : ‖u‖ ^ 2 = ∫ y, u y ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_L2]
    exact integral_congr_ae (Eventually.of_forall fun y => by ring)
  have hu2 : Integrable fun y => u y ^ 2 := by
    have := (Lp.memLp u).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp [Real.norm_eq_abs, sq_abs]
  rw [h1, h2, ← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun y => ?_) (hu2.const_mul B)
    (Eventually.of_forall fun y => ?_)
  · exact mul_nonneg (hW0 y) (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right (hWB y) (sq_nonneg _)

end Mul

/-! ### The free resolvent -/

section Resolvent

variable {k : ℝ}

theorem solvesWeak_resolvent_zero (hk : 0 < k) :
    LTFixedRank.SolvesWeak 0 k (LTFixedRank.resolvent 0 k) :=
  LTFixedRank.ResolventKernel.solvesWeak_resolvent' (γ := 1) one_pos MemLp.zero measurable_zero
    (fun _ => le_rfl) hk (LTFixedRank.Repulsive.noEigenAt_zero hk)

/-- The weak formulation of `G v = w`: `⟪∇w, ∇φ⟫ + k²⟪w, φ⟫ = ⟪v, φ⟫` for every `φ ∈ H¹`. -/
theorem exists_weak (hk : 0 < k) (v : L2) :
    ∃ w : H1, toL2 w = LTFixedRank.resolvent 0 k v ∧ ∀ φ : H1, innerU k w φ = ⟪v, toL2 φ⟫_ℝ := by
  obtain ⟨w, hw, hwv⟩ := solvesWeak_resolvent_zero hk v
  refine ⟨w, hw, fun φ => ?_⟩
  have := hwv φ
  rwa [LTFixedRank.Repulsive.formV_zero, sub_zero] at this

theorem inner_resolvent_comm (hk : 0 < k) (u v : L2) :
    ⟪LTFixedRank.resolvent 0 k u, v⟫_ℝ = ⟪u, LTFixedRank.resolvent 0 k v⟫_ℝ := by
  obtain ⟨wu, hwu, hu⟩ := exists_weak hk u
  obtain ⟨wv, hwv, hv⟩ := exists_weak hk v
  rw [← hwu, ← hwv, real_inner_comm, ← hu wv, ← hv wu, LTFixedRank.innerU_comm]

theorem inner_resolvent_eq_innerU (u v : L2) {wu wv : H1}
    (hwu : toL2 wu = LTFixedRank.resolvent 0 k u ∧ ∀ φ : H1, innerU k wu φ = ⟪u, toL2 φ⟫_ℝ)
    (hwv : toL2 wv = LTFixedRank.resolvent 0 k v) :
    ⟪u, LTFixedRank.resolvent 0 k v⟫_ℝ = innerU k wu wv := by
  rw [hwu.2 wv, hwv]

theorem inner_resolvent_self_nonneg (hk : 0 < k) (v : L2) :
    0 ≤ ⟪v, LTFixedRank.resolvent 0 k v⟫_ℝ := by
  obtain ⟨w, hw, hwv⟩ := exists_weak hk v
  rw [inner_resolvent_eq_innerU v v ⟨hw, hwv⟩ hw]
  exact Comparison.innerU_self_nonneg k w

/-- Cauchy–Schwarz for the positive form `⟪u, G v⟫`. -/
theorem sq_inner_resolvent_le (hk : 0 < k) (u v : L2) :
    ⟪u, LTFixedRank.resolvent 0 k v⟫_ℝ ^ 2 ≤
      ⟪u, LTFixedRank.resolvent 0 k u⟫_ℝ * ⟪v, LTFixedRank.resolvent 0 k v⟫_ℝ := by
  obtain ⟨wu, hwu, hwuv⟩ := exists_weak hk u
  obtain ⟨wv, hwv, hwvv⟩ := exists_weak hk v
  rw [inner_resolvent_eq_innerU u v ⟨hwu, hwuv⟩ hwv,
    inner_resolvent_eq_innerU u u ⟨hwu, hwuv⟩ hwu,
    inner_resolvent_eq_innerU v v ⟨hwv, hwvv⟩ hwv]
  exact Comparison.sq_innerU_le k wu wv

/-- `2|⟪u, G v⟫| ≤ ε ⟪u, G u⟫ + ε⁻¹ ⟪v, G v⟫`. -/
theorem two_mul_inner_resolvent_le (hk : 0 < k) (u v : L2) {ε : ℝ} (hε : 0 < ε) :
    2 * |⟪u, LTFixedRank.resolvent 0 k v⟫_ℝ| ≤
      ε * ⟪u, LTFixedRank.resolvent 0 k u⟫_ℝ + ε⁻¹ * ⟪v, LTFixedRank.resolvent 0 k v⟫_ℝ := by
  have h1 := sq_inner_resolvent_le hk u v
  have hu := inner_resolvent_self_nonneg hk u
  have hv := inner_resolvent_self_nonneg hk v
  set p := ⟪u, LTFixedRank.resolvent 0 k v⟫_ℝ
  set A := ⟪u, LTFixedRank.resolvent 0 k u⟫_ℝ
  set B := ⟪v, LTFixedRank.resolvent 0 k v⟫_ℝ
  have hεi : 0 < ε⁻¹ := inv_pos.2 hε
  have h2 : 0 ≤ (ε * A - ε⁻¹ * B) ^ 2 := sq_nonneg _
  have h3 : (2 * |p|) ^ 2 ≤ (ε * A + ε⁻¹ * B) ^ 2 := by
    have hεε : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
    have : (ε * A + ε⁻¹ * B) ^ 2 = (ε * A - ε⁻¹ * B) ^ 2 + 4 * (ε * ε⁻¹) * (A * B) := by ring
    rw [this, hεε, mul_pow, sq_abs]
    nlinarith
  have h4 : 0 ≤ ε * A + ε⁻¹ * B := by positivity
  exact (abs_le_of_sq_le_sq' h3 h4).2

theorem inner_resolvent_add_self (hk : 0 < k) (u v : L2) :
    ⟪u + v, LTFixedRank.resolvent 0 k (u + v)⟫_ℝ =
      ⟪u, LTFixedRank.resolvent 0 k u⟫_ℝ + 2 * ⟪u, LTFixedRank.resolvent 0 k v⟫_ℝ +
        ⟪v, LTFixedRank.resolvent 0 k v⟫_ℝ := by
  have h1 : ⟪v, LTFixedRank.resolvent 0 k u⟫_ℝ = ⟪u, LTFixedRank.resolvent 0 k v⟫_ℝ := by
    rw [← inner_resolvent_comm hk v u, real_inner_comm]
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, h1]
  ring

end Resolvent

/-! ### Affine changes of variables -/

section Affine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem finrank_plane : Module.finrank ℝ Plane = 2 :=
  finrank_euclideanSpace_fin

theorem integral_comp_affine (f : Plane → E) {l : ℝ} (hl : 0 < l) (b : Plane) :
    ∫ y, f (l • y - b) = (l ^ 2)⁻¹ • ∫ w, f w := by
  have h1 := Measure.integral_comp_smul (volume : Measure Plane) (fun w => f (w - b)) l
  rw [finrank_plane, abs_of_pos (by positivity)] at h1
  rw [h1, integral_sub_right_eq_self (fun w => f w) b]

omit [NormedSpace ℝ E] in
theorem integrable_comp_affine_iff {f : Plane → E} {l : ℝ} (hl : 0 < l) (b : Plane) :
    Integrable (fun y => f (l • y - b)) ↔ Integrable f := by
  have h1 := integrable_comp_smul_iff (volume : Measure Plane) (fun w => f (w - b)) hl.ne'
  rw [h1]
  constructor
  · intro h
    simpa using h.comp_sub_right (-b)
  · intro h
    exact h.comp_sub_right b

theorem affine_inv {l : ℝ} (hl : 0 < l) (b y : Plane) : l⁻¹ • ((l • y - b) + b) = y := by
  rw [sub_add_cancel, smul_smul, inv_mul_cancel₀ hl.ne', one_smul]

end Affine

end LTSmallExp.Comparison.BandGaps
