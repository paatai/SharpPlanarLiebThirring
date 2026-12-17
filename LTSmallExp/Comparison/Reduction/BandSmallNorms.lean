import LTSmallExp.Comparison.Reduction.BandSmallHyp

/-!
# Section 9: the norms of `Q`, `NᵀN` and `PᵀP` on a band

Under `BandSites.SmallHyp`, on the band rectangle (lines 1576–1600):
* `‖Q‖ ≤ C C_ξ² e^{−R/32} · 18(1 + 32/R)³` (the entries `|Q_kl| ≤ 2πC_ξ² ∫ μ̂_k G_uμ̂_l` decay
  like `e^{−|x_k − x_l|/16}`; Schur test with packing);
* `‖NᵀN‖ ≤ C C_ξ² (e^{−R/64} · 18(1 + 64/R)³)²` (`|N_ji| ≲ C_ξ e^{−|x_j − x_i|/32}`);
* `‖PᵀP‖ ≤ C C_ξ² (Tt(1 + e^{−R/32} · 18(1 + 32/R)³) +
  e^{−R'/16} · 18(1 + 16/R)³ · e^{−R'/16} · 18 · 17³)` (the tails of the slow densities, and their
  cores far from the active centers).
-/

open MeasureTheory Set Filter Topology Metric Matrix
open scoped ENNReal ComplexConjugate InnerProductSpace

noncomputable section

namespace LTSmallExp.Comparison

open BandKernel (Conc pot)

namespace BandSmall

/-! ### Off-diagonal packing sums and the Schur test -/

/-- The row sums of `B e^{−|c_k − c_l|/b}` off the diagonal, for `R`-separated points. -/
theorem sum_offDiag_exp_row {N : ℕ} (c : Fin N → Plane) {R b B : ℝ} (hR : 0 < R)
    (hb : 0 < b) (hB : 0 ≤ B) (hsep : ∀ k l, k ≠ l → R ≤ dist (c k) (c l)) (k : Fin N) :
    ∑ l, (if k = l then 0 else B * Real.exp (-(dist (c k) (c l) / b))) ≤
      B * (Real.exp (-(R / (2 * b))) * (18 * (1 + 2 * b / R) ^ 3)) := by
  have h := sum_exp_le_of_sep (Finset.univ.filter fun l => k ≠ l) c (c k) hR hb
    (fun i _ j _ hij => hsep i j hij)
    (fun j hj => by rw [dist_comm]; exact hsep k j (Finset.mem_filter.1 hj).2)
  calc ∑ l, (if k = l then 0 else B * Real.exp (-(dist (c k) (c l) / b)))
      = B * ∑ l ∈ Finset.univ.filter (fun l => k ≠ l),
          Real.exp (-(dist (c l) (c k) / b)) := by
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hkl : k = l
        · rw [ite_eq_left hkl, ite_eq_right (fun h => h hkl), mul_zero]
        · rw [ite_eq_right hkl, ite_eq_left hkl, dist_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left h hB

/-- The column sums of `B e^{−|c_k − c_l|/b}` off the diagonal, for `R`-separated points. -/
theorem sum_offDiag_exp_col {N : ℕ} (c : Fin N → Plane) {R b B : ℝ} (hR : 0 < R)
    (hb : 0 < b) (hB : 0 ≤ B) (hsep : ∀ k l, k ≠ l → R ≤ dist (c k) (c l)) (l : Fin N) :
    ∑ k, (if k = l then 0 else B * Real.exp (-(dist (c k) (c l) / b))) ≤
      B * (Real.exp (-(R / (2 * b))) * (18 * (1 + 2 * b / R) ^ 3)) := by
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
    (sum_offDiag_exp_row c hR hb hB hsep l)
  by_cases hkl : k = l
  · rw [ite_eq_left hkl, ite_eq_left hkl.symm]
  · rw [ite_eq_right hkl, ite_eq_right (Ne.symm hkl), dist_comm]

/-- The Schur test for a majorant `B e^{−|c_k − c_l|/b}` off the diagonal. -/
theorem specNorm_le_of_offDiag_exp {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (c : Fin N → Plane)
    {R b B : ℝ} (hR : 0 < R) (hb : 0 < b) (hB : 0 ≤ B)
    (hsep : ∀ k l, k ≠ l → R ≤ dist (c k) (c l))
    (hA : ∀ k l, ‖A k l‖ ≤ if k = l then 0 else B * Real.exp (-(dist (c k) (c l) / b))) :
    specNorm A ≤ B * (Real.exp (-(R / (2 * b))) * (18 * (1 + 2 * b / R) ^ 3)) :=
  specNorm_le_of_rows A _ (by positivity) hA (sum_offDiag_exp_row c hR hb hB hsep)
    (sum_offDiag_exp_col c hR hb hB hsep)

/-- The Schur test for a symmetric majorant `K I_kl` with `I_kl ∈ [0, ∞]` whose row sums are at
most `B`. -/
theorem specNorm_le_of_ennreal_rows {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (I : Fin N → Fin N → ℝ≥0∞) {K B : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hA : ∀ k l, ENNReal.ofReal ‖A k l‖ ≤ ENNReal.ofReal K * I k l)
    (hsymm : ∀ k l, I k l = I l k) (hrow : ∀ k, ∑ l, I k l ≤ ENNReal.ofReal B) :
    specNorm A ≤ K * B := by
  have hfin : ∀ k l, I k l ≠ ∞ := fun k l =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((Finset.single_le_sum (f := fun l => I k l) (fun _ _ => zero_le)
        (Finset.mem_univ l)).trans (hrow k))
  refine specNorm_le_of_rows A (fun k l => K * (I k l).toReal) (mul_nonneg hK hB)
    (fun k l => ?_) (fun k => ?_) (fun l => ?_)
  · have h := hA k l
    rw [← ENNReal.ofReal_toReal (hfin k l), ← ENNReal.ofReal_mul hK] at h
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK ENNReal.toReal_nonneg)).1 h
  · rw [← Finset.mul_sum, ← ENNReal.toReal_sum fun l _ => hfin k l]
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hB (hrow k)) hK
  · calc ∑ k, K * (I k l).toReal = ∑ k, K * (I l k).toReal :=
          Finset.sum_congr rfl fun k _ => by rw [hsymm k l]
      _ ≤ K * B := by
          rw [← Finset.mul_sum, ← ENNReal.toReal_sum fun k _ => hfin l k]
          exact mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hB (hrow l)) hK

/-! ### The slow densities against the active potentials -/

/-- The row sums `Σ_l ∫ (Σ_j ν_j) P_k P_l = ∫ (Σ_j ν_j) P_k Σ_l P_l` when the densities split as
`ν_j ≤ cp_j + tl_j`: cores `cp_j` of mass at most one, supported at distance at least `R' ≥ 1`
from the `R`-separated centers `c_l` and at mutual distance at least one, and tails with
`Σ_j tl_j ≤ Tt`. Here `P_l ≤ C₁ e^{−|x − c_l|/8}` at distance at least one from `c_l`,
`∫ P_l² ≤ C₂`, and `∫ P_k P_l ≤ C₅ e^{−|c_k − c_l|/16}` for `k ≠ l`. -/
theorem lintegral_slow_pot_le {ι : Type*} {N : ℕ} (T : Finset ι) (ν cp tl : ι → Plane → ℝ)
    (P : Fin N → Plane → ℝ≥0∞) (c : Fin N → Plane) {R R' Tt C₁ C₂ C₅ : ℝ}
    (hR : 0 < R) (hR' : 1 ≤ R') (hTt : 0 ≤ Tt) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₅ : 0 ≤ C₅)
    (hνm : ∀ j, Measurable (ν j)) (hPm : ∀ l, Measurable (P l))
    (hcpm : ∀ j, Measurable (cp j)) (hcp0 : ∀ j y, 0 ≤ cp j y) (htl0 : ∀ j y, 0 ≤ tl j y)
    (hle : ∀ j ∈ T, ∀ y, ν j y ≤ cp j y + tl j y)
    (hcp1 : ∀ j ∈ T, ∫⁻ y, ENNReal.ofReal (cp j y) ≤ 1) (htl : ∀ y, ∑ j ∈ T, tl j y ≤ Tt)
    (hfar : ∀ j ∈ T, ∀ y, cp j y ≠ 0 → ∀ l, R' ≤ dist y (c l))
    (hcpsep : ∀ j ∈ T, ∀ j' ∈ T, j ≠ j' → ∀ y y', cp j y ≠ 0 → cp j' y' ≠ 0 → 1 ≤ dist y y')
    (hsep : ∀ k l, k ≠ l → R ≤ dist (c k) (c l))
    (hP1 : ∀ l x, 1 ≤ dist x (c l) →
      P l x ≤ ENNReal.ofReal (C₁ * Real.exp (-(dist x (c l) / 8))))
    (hP2 : ∀ l, ∫⁻ x, P l x ^ 2 ≤ ENNReal.ofReal C₂)
    (hP5 : ∀ k l, k ≠ l →
      ∫⁻ x, P k x * P l x ≤ ENNReal.ofReal (C₅ * Real.exp (-(dist (c k) (c l) / 16))))
    (k : Fin N) :
    ∑ l, ∫⁻ x, (∑ j ∈ T, ENNReal.ofReal (ν j x)) * (P k x * P l x) ≤
      ENNReal.ofReal (Tt * (C₂ + C₅ * (Real.exp (-(R / 32)) * (18 * (1 + 32 / R) ^ 3))) +
        C₁ ^ 2 * Real.exp (1 / 8) * (Real.exp (-(R' / 16)) * (18 * (1 + 16 / R) ^ 3) *
          (Real.exp (-(R' / 16)) * (18 * 17 ^ 3)))) := by
  classical
  set X₃₂ := Real.exp (-(R / 32)) * (18 * (1 + 32 / R) ^ 3)
  set X₁₆ := Real.exp (-(R' / 16)) * (18 * (1 + 16 / R) ^ 3)
  set X₁₇ := Real.exp (-(R' / 16)) * (18 * 17 ^ 3)
  have hX₃₂0 : 0 ≤ X₃₂ := by positivity
  have hX₁₆0 : 0 ≤ X₁₆ := by positivity
  have hX₁₇0 : 0 ≤ X₁₇ := by positivity
  have hFm : Measurable fun x => P k x * ∑ l, P l x :=
    (hPm k).mul (Finset.measurable_sum _ fun l _ => hPm l)
  -- the row sum is one integral
  have e0 : ∑ l, ∫⁻ x, (∑ j ∈ T, ENNReal.ofReal (ν j x)) * (P k x * P l x) =
      ∫⁻ x, (∑ j ∈ T, ENNReal.ofReal (ν j x)) * (P k x * ∑ l, P l x) := by
    rw [← lintegral_finsetSum
      (f := fun l x => (∑ j ∈ T, ENNReal.ofReal (ν j x)) * (P k x * P l x)) _ fun l _ =>
      (Finset.measurable_sum _ fun j _ => (hνm j).ennreal_ofReal).mul ((hPm k).mul (hPm l))]
    refine lintegral_congr fun x => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  rw [e0]
  -- the tails: `∫ P_k Σ_l P_l ≤ C₂ + C₅ Σ_{l ≠ k} e^{−|c_k − c_l|/16}`
  have htail : ∫⁻ x, P k x * ∑ l, P l x ≤ ENNReal.ofReal (C₂ + C₅ * X₃₂) := by
    have e1 : ∫⁻ x, P k x * ∑ l, P l x = ∑ l, ∫⁻ x, P k x * P l x := by
      rw [← lintegral_finsetSum (f := fun l x => P k x * P l x) _ fun l _ =>
        (hPm k).mul (hPm l)]
      refine lintegral_congr fun x => ?_
      rw [Finset.mul_sum]
    have h2 : ∀ l, ∫⁻ x, P k x * P l x ≤ ENNReal.ofReal
        (if k = l then C₂ else C₅ * Real.exp (-(dist (c k) (c l) / 16))) := by
      intro l
      by_cases hkl : k = l
      · rw [ite_eq_left hkl, ← hkl]
        simpa only [sq] using hP2 k
      · rw [ite_eq_right hkl]
        exact hP5 k l hkl
    have h3 : ∑ l, (if k = l then C₂ else C₅ * Real.exp (-(dist (c k) (c l) / 16))) ≤
        C₂ + C₅ * X₃₂ := by
      have hs := sum_offDiag_exp_row c hR (by norm_num : (0 : ℝ) < 16) hC₅ hsep k
      rw [show (2 : ℝ) * 16 = 32 by norm_num] at hs
      have e : ∀ l, (if k = l then C₂ else C₅ * Real.exp (-(dist (c k) (c l) / 16))) =
          (if k = l then C₂ else 0) +
            (if k = l then 0 else C₅ * Real.exp (-(dist (c k) (c l) / 16))) := by
        intro l
        by_cases hkl : k = l
        · rw [ite_eq_left hkl, ite_eq_left hkl, ite_eq_left hkl, add_zero]
        · rw [ite_eq_right hkl, ite_eq_right hkl, ite_eq_right hkl, zero_add]
      rw [Finset.sum_congr rfl fun l _ => e l, Finset.sum_add_distrib, Finset.sum_ite_eq,
        ite_eq_left (Finset.mem_univ k)]
      exact add_le_add le_rfl hs
    calc ∫⁻ x, P k x * ∑ l, P l x = ∑ l, ∫⁻ x, P k x * P l x := e1
      _ ≤ ∑ l, ENNReal.ofReal
          (if k = l then C₂ else C₅ * Real.exp (-(dist (c k) (c l) / 16))) :=
          Finset.sum_le_sum fun l _ => h2 l
      _ = ENNReal.ofReal
          (∑ l, if k = l then C₂ else C₅ * Real.exp (-(dist (c k) (c l) / 16))) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun l _ => by split_ifs <;> positivity]
      _ ≤ ENNReal.ofReal (C₂ + C₅ * X₃₂) := ENNReal.ofReal_le_ofReal h3
  -- a point of each core within distance one of the distance of the core to `c_k`
  have hnear : ∀ j, ∃ y₀ : Plane, (∃ y, cp j y ≠ 0) →
      cp j y₀ ≠ 0 ∧ ∀ y, cp j y ≠ 0 → dist y₀ (c k) - 1 ≤ dist y (c k) := by
    intro j
    by_cases h : ∃ y, cp j y ≠ 0
    · obtain ⟨y₀, h1, h2⟩ := exists_near_point h (c k)
      exact ⟨y₀, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose yc hyc using hnear
  set K := C₁ ^ 2 * Real.exp (1 / 8) * X₁₆ with hK
  have hK0 : 0 ≤ K := by positivity
  -- the cores: `∫ cp_j P_k Σ_l P_l ≤ C₁² e^{1/8} X₁₆ e^{−|y_j − c_k|/8}`
  have hcore : ∀ j ∈ T, ∫⁻ x, ENNReal.ofReal (cp j x) * (P k x * ∑ l, P l x) ≤
      if ∃ y, cp j y ≠ 0 then ENNReal.ofReal (K * Real.exp (-(dist (yc j) (c k) / 8)))
      else 0 := by
    intro j hj
    by_cases hex : ∃ y, cp j y ≠ 0
    · rw [ite_eq_left hex]
      obtain ⟨-, hy2⟩ := hyc j hex
      have hpt : ∀ x, ENNReal.ofReal (cp j x) * (P k x * ∑ l, P l x) ≤
          ENNReal.ofReal (cp j x) *
            ENNReal.ofReal (K * Real.exp (-(dist (yc j) (c k) / 8))) := by
        intro x
        by_cases hx : cp j x = 0
        · rw [hx, ENNReal.ofReal_zero, zero_mul, zero_mul]
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        have hfx := hfar j hj x hx
        have hPl : ∀ l, P l x ≤ ENNReal.ofReal (C₁ * Real.exp (-(dist x (c l) / 8))) :=
          fun l => hP1 l x (hR'.trans (hfx l))
        have hsum : ∑ l, P l x ≤ ENNReal.ofReal (C₁ * X₁₆) := by
          have hpack := sum_exp_le_of_sep Finset.univ c x hR (by norm_num : (0 : ℝ) < 8)
            (fun i _ j _ hij => hsep i j hij) (fun l _ => by rw [dist_comm]; exact hfx l)
          rw [show (2 : ℝ) * 8 = 16 by norm_num] at hpack
          calc ∑ l, P l x ≤ ∑ l, ENNReal.ofReal (C₁ * Real.exp (-(dist x (c l) / 8))) :=
                Finset.sum_le_sum fun l _ => hPl l
            _ = ENNReal.ofReal (∑ l, C₁ * Real.exp (-(dist x (c l) / 8))) :=
                (ENNReal.ofReal_sum_of_nonneg fun l _ => by positivity).symm
            _ ≤ ENNReal.ofReal (C₁ * X₁₆) := by
                refine ENNReal.ofReal_le_ofReal ?_
                rw [← Finset.mul_sum]
                refine mul_le_mul_of_nonneg_left ?_ hC₁
                simpa only [dist_comm] using hpack
        have hPk : P k x ≤ ENNReal.ofReal
            (C₁ * Real.exp (1 / 8) * Real.exp (-(dist (yc j) (c k) / 8))) := by
          refine (hPl k).trans (ENNReal.ofReal_le_ofReal ?_)
          rw [mul_assoc, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC₁
          have := hy2 x hx
          linarith
        calc P k x * ∑ l, P l x
            ≤ ENNReal.ofReal (C₁ * Real.exp (1 / 8) * Real.exp (-(dist (yc j) (c k) / 8))) *
                ENNReal.ofReal (C₁ * X₁₆) := mul_le_mul' hPk hsum
          _ = ENNReal.ofReal (K * Real.exp (-(dist (yc j) (c k) / 8))) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
              congr 1
              rw [hK]
              ring
      calc ∫⁻ x, ENNReal.ofReal (cp j x) * (P k x * ∑ l, P l x)
          ≤ ∫⁻ x, ENNReal.ofReal (cp j x) *
              ENNReal.ofReal (K * Real.exp (-(dist (yc j) (c k) / 8))) := lintegral_mono hpt
        _ = (∫⁻ x, ENNReal.ofReal (cp j x)) *
              ENNReal.ofReal (K * Real.exp (-(dist (yc j) (c k) / 8))) :=
            lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
        _ ≤ 1 * ENNReal.ofReal (K * Real.exp (-(dist (yc j) (c k) / 8))) :=
            mul_le_mul_of_nonneg_right (hcp1 j hj) zero_le
        _ = _ := one_mul _
    · rw [ite_eq_right hex]
      push Not at hex
      have h0 : ∀ x, ENNReal.ofReal (cp j x) * (P k x * ∑ l, P l x) = 0 := fun x => by
        rw [hex x, ENNReal.ofReal_zero, zero_mul]
      simp only [h0, lintegral_zero, le_refl]
  set T' := T.filter fun j => ∃ y, cp j y ≠ 0
  have hcores : ∑ j ∈ T, ∫⁻ x, ENNReal.ofReal (cp j x) * (P k x * ∑ l, P l x) ≤
      ENNReal.ofReal (K * X₁₇) := by
    have hpack := sum_exp_le_of_sep T' yc (c k) (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 8)
      (fun i hi j hj hij => hcpsep i (Finset.mem_filter.1 hi).1 j (Finset.mem_filter.1 hj).1
        hij _ _ (hyc i (Finset.mem_filter.1 hi).2).1 (hyc j (Finset.mem_filter.1 hj).2).1)
      (fun j hj => hfar j (Finset.mem_filter.1 hj).1 _ (hyc j (Finset.mem_filter.1 hj).2).1 k)
    rw [show (2 : ℝ) * 8 = 16 by norm_num, show (1 : ℝ) + 16 / 1 = 17 by norm_num] at hpack
    calc ∑ j ∈ T, ∫⁻ x, ENNReal.ofReal (cp j x) * (P k x * ∑ l, P l x)
        ≤ ∑ j ∈ T, if ∃ y, cp j y ≠ 0 then
            ENNReal.ofReal (K * Real.exp (-(dist (yc j) (c k) / 8))) else 0 :=
          Finset.sum_le_sum hcore
      _ = ∑ j ∈ T', ENNReal.ofReal (K * Real.exp (-(dist (yc j) (c k) / 8))) :=
          (Finset.sum_filter _ _).symm
      _ = ENNReal.ofReal (∑ j ∈ T', K * Real.exp (-(dist (yc j) (c k) / 8))) :=
          (ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity).symm
      _ ≤ ENNReal.ofReal (K * X₁₇) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left hpack hK0
  -- the densities split into cores and tails
  have hsplit : ∀ x, ∑ j ∈ T, ENNReal.ofReal (ν j x) ≤
      (∑ j ∈ T, ENNReal.ofReal (cp j x)) + ENNReal.ofReal Tt := by
    intro x
    calc ∑ j ∈ T, ENNReal.ofReal (ν j x)
        ≤ ∑ j ∈ T, (ENNReal.ofReal (cp j x) + ENNReal.ofReal (tl j x)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [← ENNReal.ofReal_add (hcp0 j x) (htl0 j x)]
          exact ENNReal.ofReal_le_ofReal (hle j hj x)
      _ = (∑ j ∈ T, ENNReal.ofReal (cp j x)) + ∑ j ∈ T, ENNReal.ofReal (tl j x) :=
          Finset.sum_add_distrib
      _ ≤ (∑ j ∈ T, ENNReal.ofReal (cp j x)) + ENNReal.ofReal Tt := by
          refine add_le_add le_rfl ?_
          rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => htl0 j x]
          exact ENNReal.ofReal_le_ofReal (htl x)
  have hcpFm : ∀ j, Measurable fun x => ENNReal.ofReal (cp j x) * (P k x * ∑ l, P l x) :=
    fun j => (hcpm j).ennreal_ofReal.mul hFm
  calc ∫⁻ x, (∑ j ∈ T, ENNReal.ofReal (ν j x)) * (P k x * ∑ l, P l x)
      ≤ ∫⁻ x, ((∑ j ∈ T, ENNReal.ofReal (cp j x)) + ENNReal.ofReal Tt) *
          (P k x * ∑ l, P l x) :=
        lintegral_mono fun x => mul_le_mul_of_nonneg_right (hsplit x) zero_le
    _ = (∑ j ∈ T, ∫⁻ x, ENNReal.ofReal (cp j x) * (P k x * ∑ l, P l x)) +
          ENNReal.ofReal Tt * ∫⁻ x, P k x * ∑ l, P l x := by
        simp_rw [add_mul, Finset.sum_mul]
        rw [lintegral_add_left (Finset.measurable_sum _ fun j _ => hcpFm j),
          lintegral_finsetSum _ fun j _ => hcpFm j,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (K * X₁₇) + ENNReal.ofReal Tt * ENNReal.ofReal (C₂ + C₅ * X₃₂) :=
        add_le_add hcores (mul_le_mul_of_nonneg_left htail zero_le)
    _ = ENNReal.ofReal (Tt * (C₂ + C₅ * X₃₂) + C₁ ^ 2 * Real.exp (1 / 8) * (X₁₆ * X₁₇)) := by
        rw [← ENNReal.ofReal_mul hTt, ← ENNReal.ofReal_add (mul_nonneg hK0 hX₁₇0)
          (mul_nonneg hTt (add_nonneg hC₂ (mul_nonneg hC₅ hX₃₂0)))]
        congr 1
        rw [hK]
        ring

/-! ### The band -/

section Band

variable {ι : Type*}

/-- The densities of a band with nonnegative wells are nonnegative. -/
theorem band_dens_nonneg {S : BandSites ι} {κc : BandConsts} {d R R' Tt : ℝ}
    (H : S.SmallHyp κc d R R' Tt) (i : ι) (y : Plane) : 0 ≤ dens (S.bs (S.Y i)) y :=
  div_nonneg (H.W_nonneg i y) (integral_nonneg (H.W_nonneg i))

/-- A sum over the active sites, through their enumeration. -/
theorem sum_active_eq_sum_site (S : BandSites ι) {M : Type*} [AddCommMonoid M] (f : ι → M) :
    ∑ j ∈ S.active, f j = ∑ m, f (S.site m) := by
  rw [← Finset.sum_coe_sort S.active f]
  exact (Equiv.sum_comp S.enum fun i => f i.1).symm

end Band

theorem exists_specNorm_Qm_le : ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type) (S : BandSites ι)
    (κc : BandConsts) (d R R' Tt : ℝ), S.SmallHyp κc d R R' Tt → 0 ≤ κc.Cξ → d ≤ 1 / 10 →
    2 ≤ R → ∀ z ∈ bandRect d, specNorm (S.Qm κc z) ≤
      C * κc.Cξ ^ 2 * (Real.exp (-(R / 32)) * (18 * (1 + 32 / R) ^ 3)) := by
  obtain ⟨C₃, hC₃, h₃⟩ := BandKernel.lintegral_mul_pot_le
  refine ⟨2 * Real.pi * C₃, by positivity, fun ι S κc d R R' Tt H hC hd hR z hz => ?_⟩
  have hR0 : 0 < R := by linarith
  have hY := band_dens_nonneg H
  have hm : ∀ i, Measurable (dens (S.bs (S.Y i))) := fun i => measurable_dens (H.W_meas i)
  obtain ⟨hs, hu1, hu2⟩ := bandRect_sector hd hz
  choose τ a hconc using H.conc
  have hA : ∀ k l, ‖S.Qm κc z k l‖ ≤ if k = l then 0 else
      2 * Real.pi * κc.Cξ ^ 2 * C₃ *
        Real.exp (-(dist (S.xb (S.site k)) (S.xb (S.site l)) / 16)) := by
    intro k l
    by_cases hkl : k = l
    · rw [ite_eq_left hkl, hkl, BandSites.Qm, Matrix.of_apply, ite_eq_left rfl, norm_zero]
    rw [ite_eq_right hkl]
    have h1 := ofReal_norm_Qm_le S H.vec hY hm hC hs hkl
      (H.disk k _ (conj_mem_bandRect hz)) (H.disk l _ hz)
    have h2 := h₃ (uMom z) hu1 hu2 _ _ _ _ _ _ _ _ (hconc k) (hconc l)
      (by linarith [H.sep k l hkl])
    have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 zero_le)
    rw [← ENNReal.ofReal_mul (by positivity)] at h3
    exact ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3).trans (le_of_eq (by ring))
  have key := specNorm_le_of_offDiag_exp (S.Qm κc z) (fun k => S.xb (S.site k)) hR0
    (by norm_num : (0 : ℝ) < 16) (by positivity : 0 ≤ 2 * Real.pi * κc.Cξ ^ 2 * C₃) H.sep hA
  rw [show (2 : ℝ) * 16 = 32 by norm_num] at key
  exact key.trans (le_of_eq (by ring))

theorem exists_specNorm_NtN_le : ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type) (S : BandSites ι)
    (κc : BandConsts) (d R R' Tt : ℝ), S.SmallHyp κc d R R' Tt → 0 ≤ κc.Cξ → d ≤ 1 / 10 →
    2 ≤ R → ∀ z ∈ bandRect d, specNorm (S.NtN κc z) ≤
      C * κc.Cξ ^ 2 * (Real.exp (-(R / 64)) * (18 * (1 + 64 / R) ^ 3)) ^ 2 := by
  obtain ⟨C₃, hC₃, h₃⟩ := BandKernel.lintegral_mul_pot_le
  obtain ⟨C₄, hC₄, h₄⟩ := BandKernel.lintegral_mul_pot_sq_le
  refine ⟨(2 * Real.pi * (Real.sqrt C₄ + C₃)) ^ 2, by positivity,
    fun ι S κc d R R' Tt H hC hd hR z hz => ?_⟩
  have hR0 : 0 < R := by linarith
  have hY := band_dens_nonneg H
  have hm : ∀ i, Measurable (dens (S.bs (S.Y i))) := fun i => measurable_dens (H.W_meas i)
  choose τ a hconc using H.conc
  set A := 2 * Real.pi * κc.Cξ * (Real.sqrt C₄ + C₃) with hA_def
  have hA0 : 0 ≤ A := by positivity
  set n : Fin S.nAct → Fin S.nAct → ℝ := fun m k =>
    if m = k then 0 else A * Real.exp (-(dist (S.xb (S.site m)) (S.xb (S.site k)) / 32))
    with hn_def
  have hn0 : ∀ m k, 0 ≤ n m k := fun m k => by
    simp only [hn_def]
    split_ifs
    · exact le_rfl
    · positivity
  -- the columns `N_{ji}`, `j = site m`, `i = site k`, decay like `e^{−|x_j − x_i|/32}`
  have hcol : ∀ w ∈ bandRect d, ∀ m k, ‖S.nCol κc (S.site m) (S.site k) w‖ ≤ n m k := by
    intro w hw m k
    simp only [hn_def]
    by_cases hmk : m = k
    · rw [ite_eq_left hmk, hmk, BandSites.nCol, ite_eq_left rfl, norm_zero]
    rw [ite_eq_right hmk]
    obtain ⟨hsw, hw1, hw2⟩ := bandRect_sector hd hw
    have hD := H.sep m k hmk
    have h3 := h₃ (uMom w) hw1 hw2 _ _ _ _ _ _ _ _ (hconc m) (hconc k) (by linarith)
    have h4 := h₄ (uMom w) hw1 hw2 _ _ _ _ _ _ _ _ (hconc m) (hconc k) (by linarith)
    have hN := norm_nCol_le S H.vec hY hm H.W_nonneg H.W_meas hC hsw (H.disk k w hw)
      (by positivity) (by positivity) h3 h4
    refine hN.trans ?_
    set D := dist (S.xb (S.site m)) (S.xb (S.site k))
    have hD0 : 0 ≤ D := dist_nonneg
    have e1 : Real.sqrt (C₄ * Real.exp (-(D / 16))) = Real.sqrt C₄ * Real.exp (-(D / 32)) := by
      have e : Real.exp (-(D / 16)) = Real.exp (-(D / 32)) * Real.exp (-(D / 32)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [Real.sqrt_mul hC₄.le, e, Real.sqrt_mul_self (Real.exp_pos _).le]
    have e2 : Real.exp (-(D / 16)) ≤ Real.exp (-(D / 32)) := Real.exp_le_exp.2 (by linarith)
    rw [e1]
    calc 2 * Real.pi * κc.Cξ * (Real.sqrt C₄ * Real.exp (-(D / 32)) + C₃ * Real.exp (-(D / 16)))
        ≤ 2 * Real.pi * κc.Cξ *
            (Real.sqrt C₄ * Real.exp (-(D / 32)) + C₃ * Real.exp (-(D / 32))) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left e2 hC₃.le))
            (by positivity)
      _ = A * Real.exp (-(D / 32)) := by
          rw [hA_def]
          ring
  -- the entries of `NᵀN`
  have hentry : ∀ k l, ‖S.NtN κc z k l‖ ≤ ∑ m, n m k * n m l := by
    intro k l
    rw [BandSites.NtN, Matrix.of_apply, sum_active_eq_sum_site S]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    refine (norm_inner_le_norm _ _).trans ?_
    exact mul_le_mul (hcol _ (conj_mem_bandRect hz) m k) (hcol _ hz m l) (norm_nonneg _)
      (hn0 m k)
  set P := A * (Real.exp (-(R / 64)) * (18 * (1 + 64 / R) ^ 3)) with hP_def
  have hP0 : 0 ≤ P := by positivity
  have hrow_n : ∀ m, ∑ l, n m l ≤ P := by
    intro m
    have h := sum_offDiag_exp_row (fun k => S.xb (S.site k)) hR0 (by norm_num : (0 : ℝ) < 32)
      hA0 H.sep m
    rw [show (2 : ℝ) * 32 = 64 by norm_num] at h
    exact h
  have hcol_n : ∀ k, ∑ m, n m k ≤ P := by
    intro k
    have h := sum_offDiag_exp_col (fun k => S.xb (S.site k)) hR0 (by norm_num : (0 : ℝ) < 32)
      hA0 H.sep k
    rw [show (2 : ℝ) * 32 = 64 by norm_num] at h
    exact h
  have hrow : ∀ k, ∑ l, ∑ m, n m k * n m l ≤ P * P := by
    intro k
    calc ∑ l, ∑ m, n m k * n m l = ∑ m, n m k * ∑ l, n m l := by
          rw [Finset.sum_comm]
          simp_rw [Finset.mul_sum]
      _ ≤ ∑ m, n m k * P :=
          Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hrow_n m) (hn0 m k)
      _ = (∑ m, n m k) * P := (Finset.sum_mul _ _ _).symm
      _ ≤ P * P := mul_le_mul_of_nonneg_right (hcol_n k) hP0
  have hcolsum : ∀ l, ∑ k, ∑ m, n m k * n m l ≤ P * P := by
    intro l
    calc ∑ k, ∑ m, n m k * n m l = ∑ m, (∑ k, n m k) * n m l := by
          rw [Finset.sum_comm]
          simp_rw [Finset.sum_mul]
      _ ≤ ∑ m, P * n m l :=
          Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (hrow_n m) (hn0 m l)
      _ = P * ∑ m, n m l := (Finset.mul_sum _ _ _).symm
      _ ≤ P * P := mul_le_mul_of_nonneg_left (hcol_n l) hP0
  have key := specNorm_le_of_rows (S.NtN κc z) (fun k l => ∑ m, n m k * n m l)
    (mul_nonneg hP0 hP0) hentry hrow hcolsum
  refine key.trans (le_of_eq ?_)
  rw [hP_def, hA_def]
  ring

theorem exists_specNorm_PtP_le : ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type) (S : BandSites ι)
    (κc : BandConsts) (d R R' Tt : ℝ), S.SmallHyp κc d R R' Tt → 0 ≤ κc.Cξ → d ≤ 1 / 10 →
    2 ≤ R → 1 ≤ R' → 0 ≤ Tt → ∀ z ∈ bandRect d, specNorm (S.PtP κc z) ≤
      C * κc.Cξ ^ 2 * (Tt * (1 + Real.exp (-(R / 32)) * (18 * (1 + 32 / R) ^ 3)) +
        Real.exp (-(R' / 16)) * (18 * (1 + 16 / R) ^ 3) *
          (Real.exp (-(R' / 16)) * (18 * 17 ^ 3))) := by
  obtain ⟨C₁, hC₁, h₁⟩ := BandKernel.pot_le_of_one_le_dist
  obtain ⟨C₂, hC₂, h₂⟩ := BandKernel.lintegral_pot_sq_le
  obtain ⟨C₅, hC₅, h₅⟩ := BandKernel.lintegral_pot_mul_pot_le
  have hM2 : C₂ ≤ max (max C₂ C₅) (C₁ ^ 2 * Real.exp (1 / 8)) :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hM5 : C₅ ≤ max (max C₂ C₅) (C₁ ^ 2 * Real.exp (1 / 8)) :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hM1 : C₁ ^ 2 * Real.exp (1 / 8) ≤ max (max C₂ C₅) (C₁ ^ 2 * Real.exp (1 / 8)) :=
    le_max_right _ _
  have hM0 : 0 < max (max C₂ C₅) (C₁ ^ 2 * Real.exp (1 / 8)) := hC₂.trans_le hM2
  refine ⟨4 * Real.pi ^ 2 * max (max C₂ C₅) (C₁ ^ 2 * Real.exp (1 / 8)), by positivity,
    fun ι S κc d R R' Tt H hC hd hR hR' hTt z hz => ?_⟩
  set M := max (max C₂ C₅) (C₁ ^ 2 * Real.exp (1 / 8))
  have hR0 : 0 < R := by linarith
  have hY := band_dens_nonneg H
  have hm : ∀ i, Measurable (dens (S.bs (S.Y i))) := fun i => measurable_dens (H.W_meas i)
  obtain ⟨hs, hu1, hu2⟩ := bandRect_sector hd hz
  choose τ a hconc using H.conc
  obtain ⟨cp, tl, hcpm, hcp0, htl0, hle, hcp1, htl, hfar, hcpsep⟩ := H.split
  have hrow := lintegral_slow_pot_le S.slow (fun j => dens (S.bs (S.Y j))) cp tl
    (fun l => pot (uMom z) (dens (S.bs (S.Y (S.site l))))) (fun l => S.xb (S.site l))
    hR0 hR' hTt hC₁.le hC₂.le hC₅.le hm (fun l => BandKernel.measurable_pot _ (hm _))
    hcpm hcp0 htl0 hle hcp1 htl hfar hcpsep H.sep
    (fun l x hx => h₁ (uMom z) hu1 hu2 _ _ _ _ (hconc l) x hx)
    (fun l => h₂ (uMom z) hu1 hu2 _ _ _ _ (hconc l))
    (fun k l hkl => h₅ (uMom z) hu1 hu2 _ _ _ _ _ _ _ _ (hconc k) (hconc l)
      (by linarith [H.sep k l hkl]))
  set X₃₂ := Real.exp (-(R / 32)) * (18 * (1 + 32 / R) ^ 3)
  set X₁₆ := Real.exp (-(R' / 16)) * (18 * (1 + 16 / R) ^ 3)
  set X₁₇ := Real.exp (-(R' / 16)) * (18 * 17 ^ 3)
  have hX₃₂0 : 0 ≤ X₃₂ := by positivity
  have hX₁₆0 : 0 ≤ X₁₆ := by positivity
  have hX₁₇0 : 0 ≤ X₁₇ := by positivity
  have hB0 : 0 ≤ Tt * (C₂ + C₅ * X₃₂) + C₁ ^ 2 * Real.exp (1 / 8) * (X₁₆ * X₁₇) := by
    positivity
  have hnorm := specNorm_le_of_ennreal_rows (S.PtP κc z)
    (fun k l => ∫⁻ x, (∑ j ∈ S.slow, ENNReal.ofReal (dens (S.bs (S.Y j)) x)) *
      (pot (uMom z) (dens (S.bs (S.Y (S.site k)))) x *
        pot (uMom z) (dens (S.bs (S.Y (S.site l)))) x))
    (by positivity : (0 : ℝ) ≤ 4 * Real.pi ^ 2 * κc.Cξ ^ 2) hB0
    (fun k l => ofReal_norm_PtP_le S H.vec hY hm hC hs (H.disk k _ (conj_mem_bandRect hz))
      (H.disk l _ hz))
    (fun k l => lintegral_congr fun x => by ring)
    hrow
  calc specNorm (S.PtP κc z)
      ≤ 4 * Real.pi ^ 2 * κc.Cξ ^ 2 *
          (Tt * (C₂ + C₅ * X₃₂) + C₁ ^ 2 * Real.exp (1 / 8) * (X₁₆ * X₁₇)) := hnorm
    _ ≤ 4 * Real.pi ^ 2 * κc.Cξ ^ 2 * (M * (Tt * (1 + X₃₂) + X₁₆ * X₁₇)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc Tt * (C₂ + C₅ * X₃₂) + C₁ ^ 2 * Real.exp (1 / 8) * (X₁₆ * X₁₇)
            ≤ Tt * (M + M * X₃₂) + M * (X₁₆ * X₁₇) :=
              add_le_add (mul_le_mul_of_nonneg_left
                (add_le_add hM2 (mul_le_mul_of_nonneg_right hM5 hX₃₂0)) hTt)
                (mul_le_mul_of_nonneg_right hM1 (mul_nonneg hX₁₆0 hX₁₇0))
          _ = M * (Tt * (1 + X₃₂) + X₁₆ * X₁₇) := by ring
    _ = 4 * Real.pi ^ 2 * M * κc.Cξ ^ 2 * (Tt * (1 + X₃₂) + X₁₆ * X₁₇) := by ring

end BandSmall

end LTSmallExp.Comparison
