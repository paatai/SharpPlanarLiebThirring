import LTSmallExp.Comparison.Reduction.VeryFast.Holder
import LTSmallExp.Comparison.Fields.Response
import LTSmallExp.Comparison.Fields.Affine.Gradient
import LTSmallExp.Comparison.Elementary

/-!
# Very fast sites: groups, core densities and inner masses (paper, Section 9, lines 1508–1517)

* A site with pole `a > 0` gets the group index `m = ⌊log a / log 2⌋` and the disk radius
  `R = groupRad (log 2) m = 2^{-(m+1)}`, so `1/(2a) ≤ R < 1/a` (`groupIdx`). If the poles are
  within a factor `2` of the parameters `t` and the centers are `K`-separated in the units of
  the larger `t`, `K ≥ 4`, the disks are disjoint within groups (`groupSeparated_of_sep`).
* The core density `ρ = dens C` of a site with `CoreBounds` at the pole `a` is a probability
  density supported in `B(x, 1/(100a))` with `‖ρ‖_p ≤ M a^{2/Q}` (`integral_rpow_coreDens_le`).
* The inner weights: if `price D ≤ E t^r` and `D` is supported in `B(x, S/t)`, then the
  Hölder bound `‖D‖_p |B(x, S'/t)|^{1/Q} ≤ (E/L₁)^{1/p} (πS'²)^{1/Q}` does not depend on `t`
  (`rpow_price_mul_rpow_volume`).
-/

open MeasureTheory Metric Set Filter
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison.VeryFast

open LTFixedRank.Exps (p Q r)
open LTFixedRank (L1 rescale)
open AffineApprox

/-! ### Poles -/

/-- `|log(a/t)| ≤ log 2` gives `t/2 ≤ a ≤ 2t`. -/
theorem half_le_and_le_two_mul {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (h : |Real.log (a / t)| ≤ Real.log 2) : t / 2 ≤ a ∧ a ≤ 2 * t := by
  have h1 := abs_le.1 h
  have hat : a / t = Real.exp (Real.log (a / t)) := (Real.exp_log (div_pos ha ht)).symm
  have u : a / t ≤ 2 := by
    have e : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log two_pos).symm
    rw [hat, e]
    exact Real.exp_le_exp.2 h1.2
  have l : 1 / 2 ≤ a / t := by
    have e : (1 : ℝ) / 2 = Real.exp (-Real.log 2) := by
      rw [Real.exp_neg, Real.exp_log two_pos, one_div]
    rw [hat, e]
    exact Real.exp_le_exp.2 h1.1
  constructor
  · have := (le_div_iff₀ ht).1 l; linarith
  · have := (div_le_iff₀ ht).1 u; linarith

theorem log_two_gt_tenth : (1 : ℝ) / 10 < Real.log 2 := by
  have := Real.log_two_gt_d9; norm_num at this ⊢; linarith

/-! ### Dyadic groups -/

/-- The group index `m = ⌊log a / log 2⌋` of a pole `a`. -/
def groupIdx (a : ℝ) : ℤ := ⌊Real.log a / Real.log 2⌋

theorem groupRad_groupIdx_lt {a : ℝ} (ha : 0 < a) :
    groupRad (Real.log 2) (groupIdx a) < 1 / a := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h := Int.lt_floor_add_one (Real.log a / Real.log 2)
  have h' : Real.log a < ((groupIdx a : ℝ) + 1) * Real.log 2 := by
    have := (div_lt_iff₀ hl2).1 h; unfold groupIdx; linarith
  unfold groupRad
  rw [one_div, ← Real.exp_log ha, ← Real.exp_neg, Real.exp_log ha]
  exact Real.exp_lt_exp.2 (by linarith)

theorem half_inv_le_groupRad_groupIdx {a : ℝ} (ha : 0 < a) :
    1 / (2 * a) ≤ groupRad (Real.log 2) (groupIdx a) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h := Int.floor_le (Real.log a / Real.log 2)
  have h' : (groupIdx a : ℝ) * Real.log 2 ≤ Real.log a := by
    have := (le_div_iff₀ hl2).1 h; unfold groupIdx; linarith
  unfold groupRad
  have e : 1 / (2 * a) = Real.exp (-(Real.log a + Real.log 2)) := by
    rw [Real.exp_neg, ← Real.log_mul ha.ne' two_ne_zero, Real.exp_log (by positivity), one_div,
      mul_comm]
  rw [e]
  exact Real.exp_le_exp.2 (by linarith)

/-- Disks of equal group index are disjoint if poles are within a factor `2` of the parameters
`t` and the centers are `K`-separated, `K ≥ 4`, in the units of the larger parameter. -/
theorem groupSeparated_of_sep {ι' : Type*} (x : ι' → Plane) (t a : ι' → ℝ) {K : ℝ}
    (hK : 4 ≤ K) (ht : ∀ j, 0 < t j) (ha : ∀ j, 0 < a j) (hat : ∀ j, t j / 2 ≤ a j)
    (hsep : ∀ i j, i ≠ j → t i ≤ t j → K / t j ≤ dist (x i) (x j)) :
    GroupSeparated (Real.log 2) x (fun j => groupIdx (a j)) := by
  intro i j hij hm
  simp only at hm ⊢
  have hR : ∀ j, groupRad (Real.log 2) (groupIdx (a j)) < 2 / t j := fun j => by
    refine (groupRad_groupIdx_lt (ha j)).trans_le ?_
    rw [div_le_div_iff₀ (ha j) (ht j)]; linarith [hat j]
  refine ball_disjoint_ball ?_
  rw [hm]
  rcases le_total (t i) (t j) with h | h
  · have hd := hsep i j hij h
    have h4 : 4 / t j ≤ K / t j := div_le_div_of_nonneg_right hK (ht j).le
    have e : 2 / t j + 2 / t j = 4 / t j := by ring
    linarith [hR j]
  · have hd := hsep j i hij.symm h
    rw [dist_comm] at hd
    have h4 : 4 / t i ≤ K / t i := div_le_div_of_nonneg_right hK (ht i).le
    have e : 2 / t i + 2 / t i = 4 / t i := by ring
    have := hR i
    rw [hm] at this
    linarith

/-! ### Functions bounded with bounded support -/

/-- A measurable function bounded by `B` and vanishing off a closed ball is in every `L^q`. -/
theorem memLp_of_bound_of_vanish {F : Plane → ℝ} (hFm : Measurable F) {B : ℝ}
    (hB : ∀ y, |F y| ≤ B) {x : Plane} {s : ℝ} (hs : ∀ y, F y ≠ 0 → y ∈ closedBall x s)
    (q : ℝ≥0∞) : MemLp F q volume := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x)
  refine (memLp_indicator_const (s := closedBall x s) q measurableSet_closedBall.nullMeasurableSet
    B (Or.inr measure_closedBall_lt_top.ne)).of_le hFm.aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ closedBall x s
  · rw [indicator_of_mem hy, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hB0]; exact hB y
  · have : F y = 0 := by by_contra h; exact hy (hs y h)
    rw [this, norm_zero]; exact norm_nonneg _

/-! ### Core densities -/

section CoreDens

variable {g M a : ℝ} {x : Plane} {C : Plane → ℝ}

theorem coreDens_nonneg (h : CoreBounds g M a x C) (y : Plane) : 0 ≤ dens C y :=
  div_nonneg (h.nonneg y) h.mass_pos.le

theorem measurable_coreDens (h : CoreBounds g M a x C) : Measurable (dens C) :=
  h.meas.div_const _

theorem integral_coreDens (h : CoreBounds g M a x C) : ∫ y, dens C y = 1 := by
  simp only [dens]
  rw [integral_div]
  exact div_self h.mass_pos.ne'

theorem coreDens_ne_zero (h : CoreBounds g M a x C) {y : Plane} (hy : dens C y ≠ 0) :
    dist y x ≤ 1 / (100 * a) :=
  h.supp y fun hC => hy (by simp [dens, hC])

/-- The core density is in every `L^q` if the core is bounded. -/
theorem memLp_coreDens (h : CoreBounds g M a x C) {B : ℝ} (hB : ∀ y, C y ≤ B) (q : ℝ≥0∞) :
    MemLp (dens C) q volume := by
  refine memLp_of_bound_of_vanish (measurable_coreDens h) (B := B / mass C) (x := x)
    (s := 1 / (100 * a)) (fun y => ?_) (fun y hy => coreDens_ne_zero h hy) q
  rw [abs_of_nonneg (coreDens_nonneg h y)]
  exact div_le_div_of_nonneg_right (hB y) h.mass_pos.le

/-- `‖dens C‖_p ≤ M a^{2/Q}`: the bound of `CoreBounds` at the pole `a`, in physical units. -/
theorem integral_rpow_coreDens_le (hg : 0 < g) (hM : 0 ≤ M) (h : CoreBounds g M a x C) :
    (∫ y, dens C y ^ p g) ^ (1 / p g) ≤ M * a ^ (2 / Q g) := by
  have ha := h.pos
  have hp := LTFixedRank.Exps.p_pos hg
  set F := dens C
  set G := dens (rescale a x C)
  have hF0 : ∀ y, 0 ≤ F y := coreDens_nonneg h
  have hGF : ∀ y, G y = a⁻¹ ^ 2 * F (x + a⁻¹ • y) := fun y => by
    simp only [G, F, dens, mass_rescale ha x C, rescale]; ring
  have hG0 : ∀ y, 0 ≤ G y := fun y => by rw [hGF]; exact mul_nonneg (by positivity) (hF0 _)
  have hGmem : MemLp G (ENNReal.ofReal (p g)) volume :=
    h.eLpNorm_le.trans_lt ENNReal.ofReal_lt_top
  have hGint : (∫ y, G y ^ p g) ^ (1 / p g) ≤ M := by
    have e := hGmem.eLpNorm_eq_integral_rpow_norm (by simp [hp]) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp.le] at e
    have h2 := h.eLpNorm_le
    rw [e, ENNReal.ofReal_le_ofReal_iff hM] at h2
    simpa only [Real.norm_of_nonneg (hG0 _), one_div] using h2
  have hIG : ∫ y, G y ^ p g = (a⁻¹ ^ 2) ^ p g * (a ^ 2 * ∫ y, F y ^ p g) := by
    simp_rw [hGF, Real.mul_rpow (by positivity : (0 : ℝ) ≤ a⁻¹ ^ 2) (hF0 _)]
    rw [integral_const_mul, LTFixedRank.Cells.integral_comp_affine ha x (fun y => F y ^ p g)]
  set I := ∫ y, F y ^ p g
  have hI0 : 0 ≤ I := integral_nonneg fun y => Real.rpow_nonneg (hF0 y) _
  rw [hIG, Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hI0,
    ← Real.rpow_mul (by positivity), mul_one_div_cancel hp.ne', Real.rpow_one] at hGint
  have key : a ^ (2 / Q g) * (a⁻¹ ^ 2 * (a ^ 2) ^ (1 / p g)) = 1 := by
    have hQ := LTFixedRank.Exps.inv_p_add_inv_Q hg
    rw [← Real.rpow_natCast a⁻¹, Real.inv_rpow ha.le, ← Real.rpow_neg ha.le,
      ← Real.rpow_natCast a, ← Real.rpow_mul ha.le, ← Real.rpow_add ha, ← Real.rpow_add ha]
    rw [show 2 / Q g + (-((2 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) * (1 / p g)) = 2 * (1 / p g + 1 / Q g) - 2
      by push_cast; ring, hQ]
    norm_num
  calc I ^ (1 / p g) = a ^ (2 / Q g) * (a⁻¹ ^ 2 * (a ^ 2) ^ (1 / p g) * I ^ (1 / p g)) := by
        rw [← mul_assoc, key, one_mul]
    _ ≤ a ^ (2 / Q g) * M := mul_le_mul_of_nonneg_left (by rwa [mul_assoc]) (by positivity)
    _ = M * a ^ (2 / Q g) := mul_comm _ _

end CoreDens

/-! ### Inner weights -/

/-- The Hölder bound for an inner weight with `price ≤ E t^r` on a disk of radius `S/t` does not
depend on `t`: `(E t^r/L₁)^{1/p} (S/t²)^{1/Q} = (E/L₁)^{1/p} S^{1/Q}`. -/
theorem rpow_price_mul_rpow_volume {g E L₁ t S : ℝ} (hg : 0 < g) (hE : 0 ≤ E) (hL₁ : 0 < L₁)
    (ht : 0 < t) (hS : 0 ≤ S) :
    (E * t ^ r g / L₁) ^ (1 / p g) * (S / t ^ 2) ^ (1 / Q g) =
      (E / L₁) ^ (1 / p g) * S ^ (1 / Q g) := by
  have hp := LTFixedRank.Exps.p_pos hg
  rw [show E * t ^ r g / L₁ = E / L₁ * t ^ r g by ring,
    Real.mul_rpow (div_nonneg hE hL₁.le) (Real.rpow_nonneg ht.le _),
    Real.div_rpow hS (by positivity), ← Real.rpow_mul ht.le, ← Real.rpow_natCast t,
    ← Real.rpow_mul ht.le]
  have e : r g * (1 / p g) = ((2 : ℕ) : ℝ) * (1 / Q g) := by
    simp only [LTFixedRank.Exps.r, LTFixedRank.Exps.p, LTFixedRank.Exps.Q]
    field_simp
    push_cast
    ring
  rw [e]
  have : 0 < t ^ (((2 : ℕ) : ℝ) * (1 / Q g)) := Real.rpow_pos_of_pos ht _
  field_simp

/-- The `L^p` integral of an inner weight from its price. -/
theorem integral_rpow_le_of_price {g E t : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) {D : Plane → ℝ}
    (hD : price g D ≤ E * t ^ r g) :
    ∫ y, D y ^ p g ≤ E * t ^ r g / L1 g := by
  rw [price_eq] at hD
  rw [le_div_iff₀ (L1_pos hg hg1), mul_comm]
  exact hD

/-- **Inner masses**: for `D ≥ 0` supported in `B(x, S/t)` with `price D ≤ E t^r`,
`‖D‖_p |B(x, S'/t)|^{1/Q} ≤ (E/L₁)^{1/p} (πS'²)^{1/Q}` for every `S' ≥ 0`. -/
theorem rpow_integral_mul_volume_le {g E t S' : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hE : 0 ≤ E)
    (ht : 0 < t) (hS' : 0 ≤ S') {D : Plane → ℝ} (hD0 : ∀ y, 0 ≤ D y)
    (hD : price g D ≤ E * t ^ r g) (x : Plane) :
    (∫ y, D y ^ p g) ^ (1 / p g) * (volume (ball x (S' / t))).toReal ^ (1 / Q g) ≤
      (E / L1 g) ^ (1 / p g) * (Real.pi * S' ^ 2) ^ (1 / Q g) := by
  have hp := LTFixedRank.Exps.p_pos hg
  have hQ := LTFixedRank.Exps.Q_pos hg
  have hL := L1_pos hg hg1
  rw [volume_ball_toReal x (div_nonneg hS' ht.le), div_pow,
    show Real.pi * (S' ^ 2 / t ^ 2) = Real.pi * S' ^ 2 / t ^ 2 by ring]
  rw [← rpow_price_mul_rpow_volume hg hE hL ht (by positivity)]
  gcongr
  · exact integral_nonneg fun y => Real.rpow_nonneg (hD0 y) _
  · exact integral_rpow_le_of_price hg hg1 hD

end LTSmallExp.Comparison.VeryFast
