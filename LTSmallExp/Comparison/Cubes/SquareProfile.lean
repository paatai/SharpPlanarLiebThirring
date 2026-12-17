import LTSmallExp.Comparison.Cubes.LocalEst

/-!
# Section 9: the weighted gradient integrals of one site, square by square

The analytic core of (cubes) for `𝒰` for one active site, with the band weight
`W = 1_{A_*} + Σ_l e^{−9000l} 1_{A_l}` (`layerWeight As Al layerCoef`). The data: a center `X`,
the pole rate `a` of the site, a pair `G = (G_m)` of functions (the gradient columns at a fixed
`z`, `ρ = Re e^z`) with the local bound (F2) on every unit square,
`∫_{Q_n} |G_m|^{2+g} ≤ (H L(ρ dist(X, Q_n)))^{2+g}`, and brackets `B_*(n)`, `B_l(n)` with the
local estimate `|Q_n ∩ A|^{g/(4(1+g))} L(a dist(X, Q_n))² ≤ B(n)` on every unit square
(`local_estimate`). `layerBracketSum Bs Bl = Σ_n B_*(n) + Σ_l e^{−9000l} Σ_n B_l(n)`.

* `lintegral_expWeight_le` (the bound `D` of the cubes): `∫ e^{|y−X|/20} W |G|² ≤ 10⁴ H²` for
  `ρ ≥ 9/10`.
* `lintegral_expWeight_le_young` (the `𝔖_{3/2}` part): for every `λ > 0`,
  `∫ e^{|y−X|/20} W |G|² ≤ 10⁴ H²/λ² + 10⁴ H² λ Σ B` for `ρ ≥ 19/20`, `a ≤ 21/20`.
* `lintegral_layerWeight_le` (the diagonal at the mark, `ρ = a`): `∫ W |G|² ≤ 2 H² Σ B`.
* `setLIntegral_exp_neg_le` (the source term): `∫_A e^{−80|y−X|} ≤ Σ_n B(n)` for `a ≤ 26`.

## Proof sketch
`∫ = Σ_n ∫_{Q_n}` (`lintegral_eq_tsum_unitSquare`), and on `Q_n`, `|y − X| ≤ D_n + 2`,
`D_n = dist(X, Q_n)` (`Oneside.infDist_unitSquare_ge`). On `Q_n`,
`∫_{Q_n} W |G_m|² = ∫_{Q_n ∩ A_*} |G_m|² + Σ_l e^{−9000l} ∫_{Q_n ∩ A_l} |G_m|²`, and by Hölder
with exponents `(2+g)/g`, `(2+g)/2` and `|Q_n| = 1`,
`∫_{Q_n ∩ A} |G_m|² ≤ |Q_n ∩ A|^{g/(2+g)} (H L(ρ D_n))² ≤ |Q_n ∩ A|^{r} (H L(ρ D_n))²`,
`r = g/(4(1+g)) ≤ g/(2+g)`.
* `D`: `|Q_n ∩ A|^r ≤ 1`, `Σ_l e^{−9000l} ≤ 2`, `L(v)² ≤ e^{−2v}`, and
  `Σ_n e^{−c D_n} ≤ e^{2c} 2π/c²` (`tsum_exp_neg_infDist_le`).
* Young: with `V = |Q_n ∩ A|^r ≤ 1`, `V ℓ ≤ B(n)`, `ℓ = L(aD_n)²`, `φ = e^{D_n/20} L(ρD_n)²`:
  `V φ ≤ V^{2/3} φ ≤ B(n)^{2/3} φ ℓ^{−2/3} ≤ φ³ℓ^{−2}/(3λ²) + (2λ/3) B(n)` (weighted AM–GM), and
  `φ³ℓ^{−2} ≤ e^{3D/20 − 6ρD + 4aD}(1 + aD)² ≤ 4 e^{−3D/10}`.
* The diagonal: `ρ = a`, so `|Q_n ∩ A|^r (H L(aD_n))² ≤ H² B(n)`.
* The source term: `∫_{Q_n ∩ A} e^{−80|y−X|} ≤ e^{−80D_n} |Q_n ∩ A|^r` and
  `e^{−80D} L(aD)^{−2} = e^{(2a−80)D}(1 + aD) ≤ 1`.
-/

open MeasureTheory Set Metric
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison.Cubes

open LTFixedRank (L2C)

/-- The layered sum of brackets `Σ_n B_*(n) + Σ_l e^{−9000l} Σ_n B_l(n)`. -/
def layerBracketSum (Bs : (Fin 2 → ℤ) → ℝ≥0∞) (Bl : ℕ → (Fin 2 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' n, Bs n + ∑' l, ENNReal.ofReal (layerCoef l) * ∑' n, Bl l n

variable {g a ρ H : ℝ} {X : Plane} {G : Fin 2 → L2C} {As : Set Plane} {Al : ℕ → Set Plane}
  {Bs : (Fin 2 → ℤ) → ℝ≥0∞} {Bl : ℕ → (Fin 2 → ℤ) → ℝ≥0∞}

/-! ### Hölder on a part of a unit square -/

/-- **Hölder on a part of a square**: from `∫_Q |f|^{2+g} ≤ K^{2+g}` and `S ⊆ Q`,
`∫_S |f|² ≤ |S|^{g/(2+g)} K²`. -/
theorem setLIntegral_enorm_sq_le {f : Plane → ℂ} (hf : AEStronglyMeasurable f) (hg : 0 < g)
    {K : ℝ} (hK : 0 ≤ K) {Q S : Set Plane} (hSQ : S ⊆ Q)
    (h : ∫⁻ y in Q, ‖f y‖ₑ ^ (2 + g) ≤ ENNReal.ofReal (K ^ (2 + g))) :
    ∫⁻ y in S, ‖f y‖ₑ ^ 2 ≤ volume S ^ (g / (2 + g)) * ENNReal.ofReal (K ^ 2) := by
  have hconj : ((2 + g) / g).HolderConjugate ((2 + g) / 2) := by
    rw [Real.holderConjugate_iff]
    refine ⟨by rw [lt_div_iff₀ hg]; linarith, ?_⟩
    field_simp
    ring
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict S) hconj
    (f := fun _ => (1 : ℝ≥0∞)) (g := fun y => ‖f y‖ₑ ^ 2) aemeasurable_const
    (hf.eNorm.pow_const 2).restrict
  have e1 : ∫⁻ y in S, (((fun _ => (1 : ℝ≥0∞)) * fun y => ‖f y‖ₑ ^ 2 : Plane → ℝ≥0∞) y) =
      ∫⁻ y in S, ‖f y‖ₑ ^ 2 := by
    simp only [Pi.mul_apply, one_mul]
  have e2 : (∫⁻ _ in S, (1 : ℝ≥0∞) ^ ((2 + g) / g)) ^ (1 / ((2 + g) / g)) =
      volume S ^ (g / (2 + g)) := by
    rw [ENNReal.one_rpow, setLIntegral_const, one_mul, one_div_div]
  have e3 : ∫⁻ y in S, (‖f y‖ₑ ^ 2) ^ ((2 + g) / 2) = ∫⁻ y in S, ‖f y‖ₑ ^ (2 + g) := by
    refine lintegral_congr fun y => ?_
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    congr 1
    push_cast
    field_simp
  rw [e1, e2, e3] at hH
  refine hH.trans (mul_le_mul_right ?_ _)
  calc (∫⁻ y in S, ‖f y‖ₑ ^ (2 + g)) ^ (1 / ((2 + g) / 2))
      ≤ (ENNReal.ofReal (K ^ (2 + g))) ^ (1 / ((2 + g) / 2)) :=
        ENNReal.rpow_le_rpow ((lintegral_mono_set hSQ).trans h) (by positivity)
    _ = ENNReal.ofReal (K ^ 2) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.rpow_mul hK,
          show (2 + g) * (1 / ((2 + g) / 2)) = (2 : ℝ) by field_simp, Real.rpow_two]

theorem aemeasurable_sum_enorm_sq (G : Fin 2 → L2C) :
    AEMeasurable fun y => ∑ m, ‖(G m : Plane → ℂ) y‖ₑ ^ 2 :=
  Finset.aemeasurable_fun_sum _ fun m _ => (Lp.aestronglyMeasurable (G m)).eNorm.pow_const 2

theorem aemeasurable_expWeight_sum :
    AEMeasurable fun y => ENNReal.ofReal (Real.exp (1 / 20 * dist y X)) *
      ∑ m, ‖(G m : Plane → ℂ) y‖ₑ ^ 2 :=
  (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    ((measurable_id.dist measurable_const).const_mul _))).aemeasurable.mul
    (aemeasurable_sum_enorm_sq G)

theorem lintegral_expWeight_eq :
    ∫⁻ y, ENNReal.ofReal (Real.exp (1 / 20 * dist y X) * layerWeight As Al layerCoef y) *
        ∑ m, ‖(G m : Plane → ℂ) y‖ₑ ^ 2 =
      ∫⁻ y, ENNReal.ofReal (layerWeight As Al layerCoef y) *
        (ENNReal.ofReal (Real.exp (1 / 20 * dist y X)) * ∑ m, ‖(G m : Plane → ℂ) y‖ₑ ^ 2) := by
  refine lintegral_congr fun y => ?_
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
  ring

/-- The pair version on `Q_n ∩ A`: `∫_{Q_n ∩ A} Σ_m |G_m|² ≤ 2 |Q_n ∩ A|^{g/(2+g)} K²`. -/
theorem setLIntegral_inter_sum_le (hg : 0 < g) {K : ℝ} (hK : 0 ≤ K) (A : Set Plane)
    (n : Fin 2 → ℤ)
    (hG : ∀ m, ∫⁻ y in unitSquare n, ‖(G m : Plane → ℂ) y‖ₑ ^ (2 + g) ≤
      ENNReal.ofReal (K ^ (2 + g))) :
    ∫⁻ y in unitSquare n ∩ A, ∑ m, ‖(G m : Plane → ℂ) y‖ₑ ^ 2 ≤
      2 * (volume (unitSquare n ∩ A) ^ (g / (2 + g)) * ENNReal.ofReal (K ^ 2)) := by
  rw [lintegral_finsetSum' _ fun m _ =>
    ((Lp.aestronglyMeasurable (G m)).eNorm.pow_const 2).restrict]
  calc ∑ m, ∫⁻ y in unitSquare n ∩ A, ‖(G m : Plane → ℂ) y‖ₑ ^ 2
      ≤ ∑ _m : Fin 2, volume (unitSquare n ∩ A) ^ (g / (2 + g)) * ENNReal.ofReal (K ^ 2) :=
        Finset.sum_le_sum fun m _ =>
          setLIntegral_enorm_sq_le (Lp.aestronglyMeasurable _) hg hK inter_subset_left (hG m)
    _ = 2 * (volume (unitSquare n ∩ A) ^ (g / (2 + g)) * ENNReal.ofReal (K ^ 2)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num

theorem volume_inter_le_one (n : Fin 2 → ℤ) (A : Set Plane) : volume (unitSquare n ∩ A) ≤ 1 :=
  (measure_mono inter_subset_left).trans (Oneside.volume_unitSquare n).le

theorem rpow_volume_inter_le_one {s : ℝ} (hs : 0 ≤ s) (n : Fin 2 → ℤ) (A : Set Plane) :
    volume (unitSquare n ∩ A) ^ s ≤ 1 :=
  ENNReal.rpow_le_one (volume_inter_le_one n A) hs

/-- `|Q_n ∩ A|^{g/(2+g)} ≤ |Q_n ∩ A|^{g/(4(1+g))}`. -/
theorem rpow_volume_inter_le (hg : 0 < g) (n : Fin 2 → ℤ) (A : Set Plane) :
    volume (unitSquare n ∩ A) ^ (g / (2 + g)) ≤
      volume (unitSquare n ∩ A) ^ (g / (4 * (1 + g))) :=
  ENNReal.rpow_le_rpow_of_exponent_ge (volume_inter_le_one n A)
    (div_le_div_of_nonneg_left hg.le (by positivity) (by linarith))

/-! ### Square by square and layer by layer -/

theorem setLIntegral_eq_tsum_unitSquare {A : Set Plane} (hA : MeasurableSet A)
    (φ : Plane → ℝ≥0∞) : ∫⁻ y in A, φ y = ∑' n, ∫⁻ y in unitSquare n ∩ A, φ y := by
  rw [← lintegral_indicator hA, lintegral_eq_tsum_unitSquare]
  refine tsum_congr fun n => ?_
  rw [setLIntegral_indicator hA, inter_comm]

theorem dist_le_infDist_add_two {n : Fin 2 → ℤ} {y : Plane} (hy : y ∈ unitSquare n)
    (X : Plane) : dist y X ≤ infDist X (unitSquare n) + 2 := by
  have := Oneside.infDist_unitSquare_ge hy X
  rw [dist_comm]
  linarith

theorem ofReal_layerWeight (y : Plane) :
    ENNReal.ofReal (layerWeight As Al layerCoef y) =
      As.indicator 1 y + ∑' l, ENNReal.ofReal (layerCoef l) * (Al l).indicator 1 y := by
  have h0 : ∀ l, 0 ≤ layerCoef l * (Al l).indicator (1 : Plane → ℝ) y := fun l =>
    mul_nonneg (layerCoef_nonneg l) (indicator_one_nonneg _ _)
  rw [layerWeight, ENNReal.ofReal_add (indicator_one_nonneg _ _) (tsum_nonneg h0),
    ENNReal.ofReal_tsum_of_nonneg h0 (summable_layer layerCoef_nonneg summable_layerCoef y)]
  congr 1
  · by_cases hy : y ∈ As <;> simp [hy]
  · refine tsum_congr fun l => ?_
    rw [ENNReal.ofReal_mul (layerCoef_nonneg l)]
    by_cases hy : y ∈ Al l <;> simp [hy]

/-- `∫ W φ = ∫_{A_*} φ + Σ_l e^{−9000l} ∫_{A_l} φ`. -/
theorem lintegral_layerWeight_mul (hAs : MeasurableSet As) (hAl : ∀ l, MeasurableSet (Al l))
    {φ : Plane → ℝ≥0∞} (hφ : AEMeasurable φ) :
    ∫⁻ y, ENNReal.ofReal (layerWeight As Al layerCoef y) * φ y =
      (∫⁻ y in As, φ y) + ∑' l, ENNReal.ofReal (layerCoef l) * ∫⁻ y in Al l, φ y := by
  simp_rw [ofReal_layerWeight, add_mul, ← ENNReal.tsum_mul_right]
  rw [lintegral_add_left' (f := fun y => As.indicator 1 y * φ y)
      ((measurable_one.indicator hAs).aemeasurable.mul hφ),
    lintegral_tsum (f := fun l y => ENNReal.ofReal (layerCoef l) * (Al l).indicator 1 y * φ y)
      fun l => (aemeasurable_const.mul (measurable_one.indicator (hAl l)).aemeasurable).mul hφ]
  congr 1
  · rw [← lintegral_indicator hAs]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ As <;> simp [hy]
  · refine tsum_congr fun l => ?_
    rw [← lintegral_indicator (hAl l), ← lintegral_const_mul'' _ ((hφ.indicator (hAl l)))]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ Al l <;> simp [hy]

/-- Piece bounds `β + α S` on `A_*` and on every `A_l` give `3β + α (S_* + Σ_l e^{−9000l} S_l)`
for the layered integral, by `Σ_l e^{−9000l} ≤ 2`. -/
theorem lintegral_layerWeight_mul_le (hAs : MeasurableSet As)
    (hAl : ∀ l, MeasurableSet (Al l)) {φ : Plane → ℝ≥0∞} (hφ : AEMeasurable φ)
    {α β Ss : ℝ≥0∞} {Sl : ℕ → ℝ≥0∞} (hs : ∫⁻ y in As, φ y ≤ β + α * Ss)
    (hl : ∀ l, ∫⁻ y in Al l, φ y ≤ β + α * Sl l) :
    ∫⁻ y, ENNReal.ofReal (layerWeight As Al layerCoef y) * φ y ≤
      3 * β + α * (Ss + ∑' l, ENNReal.ofReal (layerCoef l) * Sl l) := by
  rw [lintegral_layerWeight_mul hAs hAl hφ]
  have hc : ∑' l, ENNReal.ofReal (layerCoef l) ≤ 2 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg layerCoef_nonneg summable_layerCoef,
      ← ENNReal.ofReal_ofNat 2]
    exact ENNReal.ofReal_le_ofReal tsum_layerCoef_le
  calc (∫⁻ y in As, φ y) + ∑' l, ENNReal.ofReal (layerCoef l) * ∫⁻ y in Al l, φ y
      ≤ (β + α * Ss) + ∑' l, ENNReal.ofReal (layerCoef l) * (β + α * Sl l) :=
        add_le_add hs (tsum_le_tsum fun l => mul_le_mul_right (hl l) _)
    _ = β + α * Ss + (∑' l, ENNReal.ofReal (layerCoef l)) * β +
          α * ∑' l, ENNReal.ofReal (layerCoef l) * Sl l := by
        simp_rw [mul_add]
        rw [tsum_add, ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
        simp_rw [mul_left_comm α]
        ring
    _ ≤ β + α * Ss + 2 * β + α * ∑' l, ENNReal.ofReal (layerCoef l) * Sl l := by gcongr
    _ = 3 * β + α * (Ss + ∑' l, ENNReal.ofReal (layerCoef l) * Sl l) := by ring

/-! ### The real inequalities -/

theorem expWeight_mul_Lfun_sq_le {D : ℝ} (hρ : 9 / 10 ≤ ρ) (hD : 0 ≤ D) :
    Real.exp (1 / 20 * (D + 2)) * Lfun (ρ * D) ^ 2 ≤
      Real.exp (1 / 10) * Real.exp (-(7 / 4 * D)) := by
  have h1 := Oneside.Lfun_sq_le_exp (show 0 ≤ ρ * D by nlinarith)
  have h2 : Real.exp (-(2 * (ρ * D))) ≤ Real.exp (-(9 / 5 * D)) :=
    Real.exp_le_exp.2 (by nlinarith)
  calc Real.exp (1 / 20 * (D + 2)) * Lfun (ρ * D) ^ 2
      ≤ Real.exp (1 / 20 * (D + 2)) * Real.exp (-(9 / 5 * D)) := by gcongr; exact h1.trans h2
    _ = Real.exp (1 / 10) * Real.exp (-(7 / 4 * D)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        ring_nf

/-- `(e^{D/20} L(ρD)²)³ ≤ 2 e^{−3D/10} (L(aD)²)²` for `ρ ≥ 19/20`, `0 < a ≤ 21/20`. -/
theorem phi_cube_le {D : ℝ} (hρ : 19 / 20 ≤ ρ) (ha : 0 < a) (ha1 : a ≤ 21 / 20) (hD : 0 ≤ D) :
    (Real.exp (1 / 20 * D) * Lfun (ρ * D) ^ 2) ^ 3 ≤
      2 * Real.exp (-(3 / 10 * D)) * (Lfun (a * D) ^ 2) ^ 2 := by
  have haD : 0 ≤ a * D := by positivity
  have hφ : (Real.exp (1 / 20 * D) * Lfun (ρ * D) ^ 2) ^ 3 ≤
      Real.exp (-(3 / 10 * D)) * Real.exp (-(21 / 4 * D)) := by
    have h1 := Oneside.Lfun_sq_le_exp (show 0 ≤ ρ * D by nlinarith)
    calc (Real.exp (1 / 20 * D) * Lfun (ρ * D) ^ 2) ^ 3
        ≤ (Real.exp (1 / 20 * D) * Real.exp (-(2 * (ρ * D)))) ^ 3 := by
          gcongr
      _ = Real.exp (3 * (1 / 20 * D + -(2 * (ρ * D)))) := by
          rw [← Real.exp_add, ← Real.exp_nat_mul]
          push_cast
          ring_nf
      _ ≤ Real.exp (-(3 / 10 * D) + -(21 / 4 * D)) := Real.exp_le_exp.2 (by nlinarith)
      _ = Real.exp (-(3 / 10 * D)) * Real.exp (-(21 / 4 * D)) := Real.exp_add _ _
  have hq : (1 + a * D) ^ 2 ≤ 2 * Real.exp (a * D) := by
    nlinarith [Real.quadratic_le_exp_of_nonneg haD]
  have hℓ : Real.exp (-(5 * (a * D))) ≤ 2 * (Lfun (a * D) ^ 2) ^ 2 := by
    rw [Oneside.Lfun_sq haD, div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
    have e : Real.exp (-(2 * (a * D))) ^ 2 = Real.exp (-(5 * (a * D))) * Real.exp (a * D) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]
      ring_nf
    rw [e]
    nlinarith [Real.exp_pos (-(5 * (a * D)))]
  have h5 : Real.exp (-(21 / 4 * D)) ≤ Real.exp (-(5 * (a * D))) :=
    Real.exp_le_exp.2 (by nlinarith)
  calc (Real.exp (1 / 20 * D) * Lfun (ρ * D) ^ 2) ^ 3
      ≤ Real.exp (-(3 / 10 * D)) * Real.exp (-(21 / 4 * D)) := hφ
    _ ≤ Real.exp (-(3 / 10 * D)) * (2 * (Lfun (a * D) ^ 2) ^ 2) := by gcongr; exact h5.trans hℓ
    _ = 2 * Real.exp (-(3 / 10 * D)) * (Lfun (a * D) ^ 2) ^ 2 := by ring

/-- If `λ ℓ < φ` and `φ³ ≤ E ℓ²` then `φ ≤ E/λ²`. -/
theorem le_div_sq_of_lt {φ ℓ lam E : ℝ} (hℓ : 0 < ℓ) (hlam : 0 < lam)
    (hφ3 : φ ^ 3 ≤ E * ℓ ^ 2) (hlt : lam * ℓ < φ) : φ ≤ E / lam ^ 2 := by
  have hφ0 : 0 < φ := lt_trans (mul_pos hlam hℓ) hlt
  rw [le_div_iff₀ (by positivity)]
  have h1 : (lam * ℓ) ^ 2 ≤ φ ^ 2 := pow_le_pow_left₀ (by positivity) hlt.le 2
  have h2 : φ * lam ^ 2 * ℓ ^ 2 ≤ E * ℓ ^ 2 := by nlinarith
  exact le_of_mul_le_mul_right h2 (by positivity)

/-- `e^{−80D} ≤ L(aD)²` for `0 < a ≤ 26`. -/
theorem exp_neg_le_Lfun_sq {D : ℝ} (ha : 0 < a) (ha1 : a ≤ 26) (hD : 0 ≤ D) :
    Real.exp (-(80 * D)) ≤ Lfun (a * D) ^ 2 := by
  rw [Oneside.Lfun_sq (by positivity), le_div_iff₀ (by positivity)]
  have h1 : 1 + a * D ≤ Real.exp ((80 - 2 * a) * D) :=
    calc 1 + a * D ≤ Real.exp (a * D) := by linarith [Real.add_one_le_exp (a * D)]
      _ ≤ Real.exp ((80 - 2 * a) * D) := Real.exp_le_exp.2 (by nlinarith)
  calc Real.exp (-(80 * D)) * (1 + a * D)
      ≤ Real.exp (-(80 * D)) * Real.exp ((80 - 2 * a) * D) := by gcongr
    _ = Real.exp (-(2 * (a * D))) := by
        rw [← Real.exp_add]
        ring_nf

/-! ### ENNReal bookkeeping -/

theorem ofReal_mul_two_mul_le {c x : ℝ} (hc : 0 ≤ c) {V : ℝ≥0∞} (hV : V ≤ 1) :
    ENNReal.ofReal c * (2 * (V * ENNReal.ofReal x)) ≤ ENNReal.ofReal (2 * c * x) := by
  calc ENNReal.ofReal c * (2 * (V * ENNReal.ofReal x))
      ≤ ENNReal.ofReal c * (2 * (1 * ENNReal.ofReal x)) := by gcongr
    _ = ENNReal.ofReal (2 * c * x) := by
        rw [one_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_ofNat]
        ring

/-- The Young step: with `V ≤ 1`, `V ℓ ≤ B` and `φ³ ≤ E ℓ²`,
`V kφ ≤ kE/λ² + kλ B`. -/
theorem young_aux {V B : ℝ≥0∞} (hV : V ≤ 1) {k φ ℓ lam E : ℝ} (hk : 0 ≤ k) (hℓ : 0 < ℓ)
    (hlam : 0 < lam) (hφ3 : φ ^ 3 ≤ E * ℓ ^ 2) (hB : V * ENNReal.ofReal ℓ ≤ B) :
    V * ENNReal.ofReal (k * φ) ≤
      ENNReal.ofReal (k * E / lam ^ 2) + ENNReal.ofReal (k * lam) * B := by
  by_cases h : φ ≤ lam * ℓ
  · refine le_add_left ?_
    calc V * ENNReal.ofReal (k * φ) ≤ V * ENNReal.ofReal (k * (lam * ℓ)) := by gcongr
      _ = ENNReal.ofReal (k * lam) * (V * ENNReal.ofReal ℓ) := by
          rw [show k * (lam * ℓ) = k * lam * ℓ by ring, ENNReal.ofReal_mul (by positivity)]
          ring
      _ ≤ ENNReal.ofReal (k * lam) * B := by gcongr
  · push Not at h
    refine le_add_right ?_
    have hφ := le_div_sq_of_lt hℓ hlam hφ3 h
    calc V * ENNReal.ofReal (k * φ) ≤ 1 * ENNReal.ofReal (k * φ) := by gcongr
      _ ≤ ENNReal.ofReal (k * E / lam ^ 2) := by
          rw [one_mul, mul_div_assoc]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hφ hk)

/-- On `Q_n ∩ A` the weight `e^{|y−X|/20}` is at most `e^{(D_n+2)/20}`. -/
theorem setLIntegral_inter_exp_le (hg : 0 < g) {K : ℝ} (hK : 0 ≤ K) {A : Set Plane}
    (hA : MeasurableSet A) (n : Fin 2 → ℤ)
    (hG : ∀ m, ∫⁻ y in unitSquare n, ‖(G m : Plane → ℂ) y‖ₑ ^ (2 + g) ≤
      ENNReal.ofReal (K ^ (2 + g))) :
    ∫⁻ y in unitSquare n ∩ A, ENNReal.ofReal (Real.exp (1 / 20 * dist y X)) *
        ∑ m, ‖(G m : Plane → ℂ) y‖ₑ ^ 2 ≤
      ENNReal.ofReal (Real.exp (1 / 20 * (infDist X (unitSquare n) + 2))) *
        (2 * (volume (unitSquare n ∩ A) ^ (g / (2 + g)) * ENNReal.ofReal (K ^ 2))) := by
  calc ∫⁻ y in unitSquare n ∩ A, ENNReal.ofReal (Real.exp (1 / 20 * dist y X)) *
          ∑ m, ‖(G m : Plane → ℂ) y‖ₑ ^ 2
      ≤ ∫⁻ y in unitSquare n ∩ A,
          ENNReal.ofReal (Real.exp (1 / 20 * (infDist X (unitSquare n) + 2))) *
            ∑ m, ‖(G m : Plane → ℂ) y‖ₑ ^ 2 := by
        refine setLIntegral_mono' ((measurableSet_unitSquare n).inter hA) fun y hy => ?_
        gcongr
        exact dist_le_infDist_add_two hy.1 X
    _ = ENNReal.ofReal (Real.exp (1 / 20 * (infDist X (unitSquare n) + 2))) *
          ∫⁻ y in unitSquare n ∩ A, ∑ m, ‖(G m : Plane → ℂ) y‖ₑ ^ 2 :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := by gcongr; exact setLIntegral_inter_sum_le hg hK A n hG

/-- **The bound `D`**: `∫ e^{|y−X|/20} W |G|² ≤ 10⁴ H²`. -/
theorem lintegral_expWeight_le (hg : 0 < g) (hg1 : g ≤ 1) (hH : 0 ≤ H) (hρ : 9 / 10 ≤ ρ)
    (hAs : MeasurableSet As) (hAl : ∀ l, MeasurableSet (Al l))
    (hG : ∀ m n, ∫⁻ y in unitSquare n, ‖(G m : Plane → ℂ) y‖ₑ ^ (2 + g) ≤
      ENNReal.ofReal ((H * Lfun (ρ * infDist X (unitSquare n))) ^ (2 + g))) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (1 / 20 * dist y X) * layerWeight As Al layerCoef y) *
        ∑ m, ‖(G m : Plane → ℂ) y‖ₑ ^ 2 ≤ ENNReal.ofReal (10 ^ 4 * H ^ 2) := by
  rw [lintegral_expWeight_eq]
  have hpiece : ∀ A : Set Plane, MeasurableSet A →
      ∫⁻ y in A, ENNReal.ofReal (Real.exp (1 / 20 * dist y X)) *
          ∑ m, ‖(G m : Plane → ℂ) y‖ₑ ^ 2 ≤
        ENNReal.ofReal (2 * Real.exp (1 / 10) * H ^ 2 *
          (Real.exp (2 * (7 / 4)) * (2 * Real.pi / (7 / 4) ^ 2))) + 0 * 0 := by
    intro A hA
    rw [mul_zero, add_zero, setLIntegral_eq_tsum_unitSquare hA]
    calc ∑' n, ∫⁻ y in unitSquare n ∩ A, ENNReal.ofReal (Real.exp (1 / 20 * dist y X)) *
            ∑ m, ‖(G m : Plane → ℂ) y‖ₑ ^ 2
        ≤ ∑' n, ENNReal.ofReal (2 * Real.exp (1 / 10) * H ^ 2) *
            ENNReal.ofReal (Real.exp (-(7 / 4 * infDist X (unitSquare n)))) := by
          refine tsum_le_tsum fun n => ?_
          have hD0 : 0 ≤ infDist X (unitSquare n) := infDist_nonneg
          refine (setLIntegral_inter_exp_le hg (mul_nonneg hH (Lfun_nonneg _)) hA n
            fun m => hG m n).trans ?_
          refine (ofReal_mul_two_mul_le (Real.exp_pos _).le
            (rpow_volume_inter_le_one (by positivity) n A)).trans ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h := expWeight_mul_Lfun_sq_le hρ hD0
          calc 2 * Real.exp (1 / 20 * (infDist X (unitSquare n) + 2)) *
                (H * Lfun (ρ * infDist X (unitSquare n))) ^ 2
              = 2 * H ^ 2 * (Real.exp (1 / 20 * (infDist X (unitSquare n) + 2)) *
                  Lfun (ρ * infDist X (unitSquare n)) ^ 2) := by ring
            _ ≤ 2 * H ^ 2 * (Real.exp (1 / 10) *
                  Real.exp (-(7 / 4 * infDist X (unitSquare n)))) := by gcongr
            _ = 2 * Real.exp (1 / 10) * H ^ 2 *
                  Real.exp (-(7 / 4 * infDist X (unitSquare n))) := by ring
      _ = ENNReal.ofReal (2 * Real.exp (1 / 10) * H ^ 2) *
            ∑' n, ENNReal.ofReal (Real.exp (-(7 / 4 * infDist X (unitSquare n)))) :=
          ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (2 * Real.exp (1 / 10) * H ^ 2) *
            ENNReal.ofReal (Real.exp (2 * (7 / 4)) * (2 * Real.pi / (7 / 4) ^ 2)) := by
          gcongr
          exact tsum_exp_neg_infDist_le (by norm_num) X
      _ = _ := (ENNReal.ofReal_mul (by positivity)).symm
  refine (lintegral_layerWeight_mul_le hAs hAl aemeasurable_expWeight_sum (hpiece As hAs)
    fun l => hpiece (Al l) (hAl l)).trans ?_
  rw [zero_mul, add_zero, ← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have he : Real.exp (1 / 10) * Real.exp (2 * (7 / 4)) ≤ 55 := by
    rw [← Real.exp_add]
    calc Real.exp (1 / 10 + 2 * (7 / 4)) ≤ Real.exp 4 := Real.exp_le_exp.2 (by norm_num)
      _ = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 2.7182818286 ^ 4 := by gcongr; exact Real.exp_one_lt_d9.le
      _ ≤ 55 := by norm_num
  calc 3 * (2 * Real.exp (1 / 10) * H ^ 2 *
        (Real.exp (2 * (7 / 4)) * (2 * Real.pi / (7 / 4) ^ 2)))
      = Real.exp (1 / 10) * Real.exp (2 * (7 / 4)) * Real.pi *
          (12 / (7 / 4) ^ 2 * H ^ 2) := by ring
    _ ≤ 55 * 3.15 * (12 / (7 / 4) ^ 2 * H ^ 2) := by gcongr; exact Real.pi_lt_d2.le
    _ = 55 * 3.15 * (12 / (7 / 4) ^ 2) * H ^ 2 := by ring
    _ ≤ 10 ^ 4 * H ^ 2 := by gcongr; norm_num

/-- **The Young bound**: for every `λ > 0`,
`∫ e^{|y−X|/20} W |G|² ≤ 10⁴ H²/λ² + 10⁴ H² λ Σ B`. -/
theorem lintegral_expWeight_le_young (hg : 0 < g) (hg1 : g ≤ 1) (hH : 0 ≤ H) (ha : 0 < a)
    (ha1 : a ≤ 21 / 20) (hρ : 19 / 20 ≤ ρ) (hAs : MeasurableSet As)
    (hAl : ∀ l, MeasurableSet (Al l))
    (hG : ∀ m n, ∫⁻ y in unitSquare n, ‖(G m : Plane → ℂ) y‖ₑ ^ (2 + g) ≤
      ENNReal.ofReal ((H * Lfun (ρ * infDist X (unitSquare n))) ^ (2 + g)))
    (hBs : ∀ n, volume (unitSquare n ∩ As) ^ (g / (4 * (1 + g))) *
      ENNReal.ofReal (Lfun (a * infDist X (unitSquare n)) ^ 2) ≤ Bs n)
    (hBl : ∀ l n, volume (unitSquare n ∩ Al l) ^ (g / (4 * (1 + g))) *
      ENNReal.ofReal (Lfun (a * infDist X (unitSquare n)) ^ 2) ≤ Bl l n)
    {lam : ℝ} (hlam : 0 < lam) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (1 / 20 * dist y X) * layerWeight As Al layerCoef y) *
        ∑ m, ‖(G m : Plane → ℂ) y‖ₑ ^ 2 ≤
      ENNReal.ofReal (10 ^ 4 * H ^ 2 / lam ^ 2) +
        ENNReal.ofReal (10 ^ 4 * H ^ 2 * lam) * layerBracketSum Bs Bl := by
  rw [lintegral_expWeight_eq]
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = 2 * Real.exp (1 / 10) * H ^ 2 := ⟨_, rfl⟩
  have hk0 : 0 ≤ k := by rw [hk]; positivity
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = Real.exp (2 * (3 / 10)) * (2 * Real.pi / (3 / 10) ^ 2) :=
    ⟨_, rfl⟩
  have hpiece : ∀ (A : Set Plane) (BA : (Fin 2 → ℤ) → ℝ≥0∞), MeasurableSet A →
      (∀ n, volume (unitSquare n ∩ A) ^ (g / (4 * (1 + g))) *
        ENNReal.ofReal (Lfun (a * infDist X (unitSquare n)) ^ 2) ≤ BA n) →
      ∫⁻ y in A, ENNReal.ofReal (Real.exp (1 / 20 * dist y X)) *
          ∑ m, ‖(G m : Plane → ℂ) y‖ₑ ^ 2 ≤
        ENNReal.ofReal (k * 2 / lam ^ 2 * T) + ENNReal.ofReal (k * lam) * ∑' n, BA n := by
    intro A BA hA hBA
    rw [setLIntegral_eq_tsum_unitSquare hA]
    calc ∑' n, ∫⁻ y in unitSquare n ∩ A, ENNReal.ofReal (Real.exp (1 / 20 * dist y X)) *
            ∑ m, ‖(G m : Plane → ℂ) y‖ₑ ^ 2
        ≤ ∑' n, (ENNReal.ofReal (k * 2 / lam ^ 2) *
            ENNReal.ofReal (Real.exp (-(3 / 10 * infDist X (unitSquare n)))) +
              ENNReal.ofReal (k * lam) * BA n) := by
          refine tsum_le_tsum fun n => ?_
          have hD0 : 0 ≤ infDist X (unitSquare n) := infDist_nonneg
          have hℓ : 0 < Lfun (a * infDist X (unitSquare n)) ^ 2 :=
            pow_pos (OneSiteKernel.Lfun_pos (by positivity)) 2
          refine (setLIntegral_inter_exp_le hg (mul_nonneg hH (Lfun_nonneg _)) hA n
            fun m => hG m n).trans ?_
          have e : k * (Real.exp (1 / 20 * infDist X (unitSquare n)) *
              Lfun (ρ * infDist X (unitSquare n)) ^ 2) =
              2 * Real.exp (1 / 20 * (infDist X (unitSquare n) + 2)) *
                (H * Lfun (ρ * infDist X (unitSquare n))) ^ 2 := by
            rw [hk, show 1 / 20 * (infDist X (unitSquare n) + 2) =
              1 / 10 + 1 / 20 * infDist X (unitSquare n) by ring, Real.exp_add]
            ring
          calc ENNReal.ofReal (Real.exp (1 / 20 * (infDist X (unitSquare n) + 2))) *
                (2 * (volume (unitSquare n ∩ A) ^ (g / (2 + g)) *
                  ENNReal.ofReal ((H * Lfun (ρ * infDist X (unitSquare n))) ^ 2)))
              = volume (unitSquare n ∩ A) ^ (g / (2 + g)) *
                  ENNReal.ofReal (k * (Real.exp (1 / 20 * infDist X (unitSquare n)) *
                    Lfun (ρ * infDist X (unitSquare n)) ^ 2)) := by
                rw [e, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
                  ENNReal.ofReal_ofNat]
                ring
            _ ≤ volume (unitSquare n ∩ A) ^ (g / (4 * (1 + g))) *
                  ENNReal.ofReal (k * (Real.exp (1 / 20 * infDist X (unitSquare n)) *
                    Lfun (ρ * infDist X (unitSquare n)) ^ 2)) := by
                gcongr ?_ * _
                exact rpow_volume_inter_le hg n A
            _ ≤ ENNReal.ofReal (k * (2 * Real.exp (-(3 / 10 * infDist X (unitSquare n)))) /
                  lam ^ 2) + ENNReal.ofReal (k * lam) * BA n :=
                young_aux (rpow_volume_inter_le_one (by positivity) n A) hk0 hℓ hlam
                  (phi_cube_le hρ ha ha1 hD0) (hBA n)
            _ = ENNReal.ofReal (k * 2 / lam ^ 2) *
                  ENNReal.ofReal (Real.exp (-(3 / 10 * infDist X (unitSquare n)))) +
                    ENNReal.ofReal (k * lam) * BA n := by
                rw [show k * (2 * Real.exp (-(3 / 10 * infDist X (unitSquare n)))) / lam ^ 2 =
                  k * 2 / lam ^ 2 * Real.exp (-(3 / 10 * infDist X (unitSquare n))) by ring,
                  ENNReal.ofReal_mul (div_nonneg (by linarith) (sq_nonneg lam))]
      _ = ENNReal.ofReal (k * 2 / lam ^ 2) *
            ∑' n, ENNReal.ofReal (Real.exp (-(3 / 10 * infDist X (unitSquare n)))) +
              ENNReal.ofReal (k * lam) * ∑' n, BA n := by
          rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      _ ≤ ENNReal.ofReal (k * 2 / lam ^ 2) * ENNReal.ofReal T +
            ENNReal.ofReal (k * lam) * ∑' n, BA n := by
          rw [hT]
          gcongr
          exact tsum_exp_neg_infDist_le (by norm_num) X
      _ = _ := by rw [← ENNReal.ofReal_mul (div_nonneg (by linarith) (sq_nonneg lam))]
  refine (lintegral_layerWeight_mul_le hAs hAl aemeasurable_expWeight_sum
    (hpiece As Bs hAs hBs) fun l => hpiece (Al l) (Bl l) (hAl l) (hBl l)).trans ?_
  unfold layerBracketSum
  gcongr ?_ + ?_ * _
  · rw [← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have he : Real.exp (1 / 10) * Real.exp (2 * (3 / 10)) ≤ 2.7182818286 := by
      rw [← Real.exp_add]
      calc Real.exp (1 / 10 + 2 * (3 / 10)) ≤ Real.exp 1 := Real.exp_le_exp.2 (by norm_num)
        _ ≤ 2.7182818286 := Real.exp_one_lt_d9.le
    calc 3 * (k * 2 / lam ^ 2 * T)
        = Real.exp (1 / 10) * Real.exp (2 * (3 / 10)) * Real.pi *
            ((24 / (3 / 10) ^ 2) * (H ^ 2 / lam ^ 2)) := by rw [hk, hT]; ring
      _ ≤ 2.7182818286 * 3.15 * ((24 / (3 / 10) ^ 2) * (H ^ 2 / lam ^ 2)) := by
          gcongr
          exact Real.pi_lt_d2.le
      _ = 2.7182818286 * 3.15 * (24 / (3 / 10) ^ 2) * (H ^ 2 / lam ^ 2) := by ring
      _ ≤ 10 ^ 4 * (H ^ 2 / lam ^ 2) := by gcongr; norm_num
      _ = 10 ^ 4 * H ^ 2 / lam ^ 2 := by ring
  · refine ENNReal.ofReal_le_ofReal ?_
    have he : Real.exp (1 / 10) ≤ 2.7182818286 :=
      (Real.exp_le_exp.2 (by norm_num)).trans Real.exp_one_lt_d9.le
    calc k * lam = 2 * Real.exp (1 / 10) * (H ^ 2 * lam) := by rw [hk]; ring
      _ ≤ 2 * 2.7182818286 * (H ^ 2 * lam) := by gcongr
      _ ≤ 10 ^ 4 * (H ^ 2 * lam) := by gcongr; norm_num
      _ = 10 ^ 4 * H ^ 2 * lam := by ring

/-- **The diagonal at the mark** (`ρ = a`): `∫ W |G|² ≤ 2 H² Σ B`. -/
theorem lintegral_layerWeight_le (hg : 0 < g) (hg1 : g ≤ 1) (hH : 0 ≤ H) (ha : 0 < a)
    (hAs : MeasurableSet As) (hAl : ∀ l, MeasurableSet (Al l))
    (hG : ∀ m n, ∫⁻ y in unitSquare n, ‖(G m : Plane → ℂ) y‖ₑ ^ (2 + g) ≤
      ENNReal.ofReal ((H * Lfun (a * infDist X (unitSquare n))) ^ (2 + g)))
    (hBs : ∀ n, volume (unitSquare n ∩ As) ^ (g / (4 * (1 + g))) *
      ENNReal.ofReal (Lfun (a * infDist X (unitSquare n)) ^ 2) ≤ Bs n)
    (hBl : ∀ l n, volume (unitSquare n ∩ Al l) ^ (g / (4 * (1 + g))) *
      ENNReal.ofReal (Lfun (a * infDist X (unitSquare n)) ^ 2) ≤ Bl l n) :
    ∫⁻ y, ENNReal.ofReal (layerWeight As Al layerCoef y) * ∑ m, ‖(G m : Plane → ℂ) y‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 * H ^ 2) * layerBracketSum Bs Bl := by
  have hpiece : ∀ (A : Set Plane) (BA : (Fin 2 → ℤ) → ℝ≥0∞), MeasurableSet A →
      (∀ n, volume (unitSquare n ∩ A) ^ (g / (4 * (1 + g))) *
        ENNReal.ofReal (Lfun (a * infDist X (unitSquare n)) ^ 2) ≤ BA n) →
      ∫⁻ y in A, ∑ m, ‖(G m : Plane → ℂ) y‖ₑ ^ 2 ≤
        0 + ENNReal.ofReal (2 * H ^ 2) * ∑' n, BA n := by
    intro A BA hA hBA
    rw [zero_add, setLIntegral_eq_tsum_unitSquare hA, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun n => ?_
    refine (setLIntegral_inter_sum_le hg (mul_nonneg hH (Lfun_nonneg _)) A n
      fun m => hG m n).trans ?_
    calc 2 * (volume (unitSquare n ∩ A) ^ (g / (2 + g)) *
          ENNReal.ofReal ((H * Lfun (a * infDist X (unitSquare n))) ^ 2))
        ≤ 2 * (volume (unitSquare n ∩ A) ^ (g / (4 * (1 + g))) *
          ENNReal.ofReal ((H * Lfun (a * infDist X (unitSquare n))) ^ 2)) := by
          gcongr 2 * (?_ * _)
          exact rpow_volume_inter_le hg n A
      _ = ENNReal.ofReal (2 * H ^ 2) * (volume (unitSquare n ∩ A) ^ (g / (4 * (1 + g))) *
            ENNReal.ofReal (Lfun (a * infDist X (unitSquare n)) ^ 2)) := by
          rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg H), ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_ofNat]
          ring
      _ ≤ ENNReal.ofReal (2 * H ^ 2) * BA n := by gcongr; exact hBA n
  have h := lintegral_layerWeight_mul_le hAs hAl (aemeasurable_sum_enorm_sq G)
    (hpiece As Bs hAs hBs) fun l => hpiece (Al l) (Bl l) (hAl l) (hBl l)
  rw [mul_zero, zero_add] at h
  exact h

/-- **The source term**: `∫_A e^{−80|y−X|} ≤ Σ_n B(n)`. -/
theorem setLIntegral_exp_neg_le (hg : 0 < g) (hg1 : g ≤ 1) (ha : 0 < a) (ha1 : a ≤ 26)
    {A : Set Plane} (hA : MeasurableSet A) {B : (Fin 2 → ℤ) → ℝ≥0∞}
    (hB : ∀ n, volume (unitSquare n ∩ A) ^ (g / (4 * (1 + g))) *
      ENNReal.ofReal (Lfun (a * infDist X (unitSquare n)) ^ 2) ≤ B n) :
    ∫⁻ y in A, ENNReal.ofReal (Real.exp (-(80 * dist y X))) ≤ ∑' n, B n := by
  rw [setLIntegral_eq_tsum_unitSquare hA]
  refine tsum_le_tsum fun n => ?_
  have hD0 : 0 ≤ infDist X (unitSquare n) := infDist_nonneg
  have hr1 : g / (4 * (1 + g)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  calc ∫⁻ y in unitSquare n ∩ A, ENNReal.ofReal (Real.exp (-(80 * dist y X)))
      ≤ ∫⁻ _ in unitSquare n ∩ A,
          ENNReal.ofReal (Real.exp (-(80 * infDist X (unitSquare n)))) := by
        refine setLIntegral_mono' ((measurableSet_unitSquare n).inter hA) fun y hy => ?_
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        have := infDist_le_dist_of_mem (x := X) hy.1
        rw [dist_comm] at this
        linarith
    _ = ENNReal.ofReal (Real.exp (-(80 * infDist X (unitSquare n)))) *
          volume (unitSquare n ∩ A) := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal (Lfun (a * infDist X (unitSquare n)) ^ 2) *
          volume (unitSquare n ∩ A) ^ (g / (4 * (1 + g))) := by
        gcongr
        · exact exp_neg_le_Lfun_sq ha ha1 hD0
        · calc volume (unitSquare n ∩ A) = volume (unitSquare n ∩ A) ^ (1 : ℝ) :=
                (ENNReal.rpow_one _).symm
            _ ≤ _ := ENNReal.rpow_le_rpow_of_exponent_ge (volume_inter_le_one n A) hr1
    _ = volume (unitSquare n ∩ A) ^ (g / (4 * (1 + g))) *
          ENNReal.ofReal (Lfun (a * infDist X (unitSquare n)) ^ 2) := mul_comm _ _
    _ ≤ B n := hB n

end LTSmallExp.Comparison.Cubes
