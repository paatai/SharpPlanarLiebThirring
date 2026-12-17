import LTSmallExp.Comparison.Reduction.VeryFast.Holder
import LTSmallExp.Comparison.Fields.Affine.Defs

/-!
# One very fast site: the pointwise decomposition (paper, Section 9, lines 1517–1518)

For a site with center `x₀`, disk `B = B(x₀, R)`, `L ≥ 1`, an inner weight `D ≥ 0` supported in
`LB`, a probability density `ρ` supported in `B`, a continuous `φ` with affine approximation
`P = affineApprox R x₀ φ` and remainder `r = φ - P`, and a continuous `u` whose oscillation
between `supp D` and `B` is at most `O`, put `w = φ + u` and `A w = ∫ w ρ`. On `supp D`

  `|w| ≤ |A w| + 2L R|∇P| + O + |r| + |A r|`

(line 1518, with `osc u` bounded by `O`), and Hölder with `(p, Q)` gives (`site_bound`)

  `∫ D w² ≤ 5 m (|A w|² + 4L² (R|∇P|)² + O²)
      + 5 (m ‖ρ‖_p + ‖D‖_p) (∫_{LB} |r|^{2Q})^{1/Q}`,     `m = ∫ D`.
-/

open MeasureTheory Metric Set Filter
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison.VeryFast

open LTFixedRank.Exps (p Q)
open AffineApprox

/-- A continuous function times an integrable function vanishing off a closed ball is
integrable. -/
theorem integrable_mul_of_vanish {F ρ : Plane → ℝ} (hF : Continuous F) (hρ : Integrable ρ)
    {x₀ : Plane} {s : ℝ} (hρs : ∀ y, ρ y ≠ 0 → y ∈ closedBall x₀ s) :
    Integrable fun y => F y * ρ y := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall x₀ s).exists_bound_of_continuousOn hF.continuousOn
  have e : (fun y => F y * ρ y) = fun y => (closedBall x₀ s).indicator F y * ρ y := by
    funext y
    by_cases hy : y ∈ closedBall x₀ s
    · rw [indicator_of_mem hy]
    · have : ρ y = 0 := by by_contra h; exact hy (hρs y h)
      rw [this, mul_zero, mul_zero]
  rw [e]
  refine hρ.bdd_mul (c := max C 0)
    (hF.aestronglyMeasurable.indicator measurableSet_closedBall) (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ closedBall x₀ s
  · rw [indicator_of_mem hy]; exact (hC y hy).trans (le_max_left _ _)
  · rw [indicator_of_notMem hy, norm_zero]; exact le_max_right _ _

/-- `(a + b + c + d + e)² ≤ 5 (a² + b² + c² + d² + e²)`. -/
theorem sq_add5_le (a b c d e : ℝ) :
    (a + b + c + d + e) ^ 2 ≤ 5 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (a - e),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (b - e), sq_nonneg (c - d), sq_nonneg (c - e),
    sq_nonneg (d - e)]

/-- `|F y - ∫ F ρ| ≤ B` for a probability density `ρ` if `|F y - F z| ≤ B` wherever `ρ z ≠ 0`. -/
theorem abs_sub_integral_mul_le {F ρ : Plane → ℝ} (hρ0 : ∀ z, 0 ≤ ρ z) (hρ : Integrable ρ)
    (hρ1 : ∫ z, ρ z = 1) (hFρ : Integrable fun z => F z * ρ z) {y : Plane} {B : ℝ}
    (hB : ∀ z, ρ z ≠ 0 → |F y - F z| ≤ B) :
    |F y - ∫ z, F z * ρ z| ≤ B := by
  have e : F y - ∫ z, F z * ρ z = ∫ z, (F y - F z) * ρ z := by
    rw [show (fun z => (F y - F z) * ρ z) = fun z => F y * ρ z - F z * ρ z by
      funext z; ring, integral_sub (hρ.const_mul _) hFρ, integral_const_mul, hρ1, mul_one]
  rw [e]
  calc |∫ z, (F y - F z) * ρ z| ≤ ∫ z, |(F y - F z) * ρ z| := abs_integral_le_integral_abs
    _ ≤ ∫ z, B * ρ z := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun z => abs_nonneg _)
          (hρ.const_mul B) (Eventually.of_forall fun z => ?_)
        simp only
        rw [abs_mul, abs_of_nonneg (hρ0 z)]
        by_cases hz : ρ z = 0
        · rw [hz]; simp
        · exact mul_le_mul_of_nonneg_right (hB z hz) (hρ0 z)
    _ = B := by rw [integral_const_mul, hρ1, mul_one]

/-- `(∫ r ρ)² ≤ ∫ ρ r²` for a probability density `ρ`. -/
theorem sq_integral_mul_le {r ρ : Plane → ℝ} (hρ0 : ∀ z, 0 ≤ ρ z) (hρ : Integrable ρ)
    (hρ1 : ∫ z, ρ z = 1) (hrρ : Integrable fun z => r z * ρ z)
    (hr2ρ : Integrable fun z => ρ z * r z ^ 2) :
    (∫ z, r z * ρ z) ^ 2 ≤ ∫ z, ρ z * r z ^ 2 := by
  set m := ∫ z, r z * ρ z
  have h0 : 0 ≤ ∫ z, ρ z * (r z - m) ^ 2 :=
    integral_nonneg fun z => mul_nonneg (hρ0 z) (sq_nonneg _)
  have e : ∫ z, ρ z * (r z - m) ^ 2 = (∫ z, ρ z * r z ^ 2) - m ^ 2 := by
    have e1 : (fun z => ρ z * (r z - m) ^ 2) =
        fun z => ρ z * r z ^ 2 - (2 * m) * (r z * ρ z) + m ^ 2 * ρ z := by
      funext z; ring
    have i1 : Integrable fun z => ρ z * r z ^ 2 - 2 * m * (r z * ρ z) :=
      hr2ρ.sub (hrρ.const_mul _)
    have i2 : Integrable fun z => 2 * m * (r z * ρ z) := hrρ.const_mul _
    rw [e1, integral_add i1 (hρ.const_mul _), integral_sub hr2ρ i2, integral_const_mul,
      integral_const_mul, hρ1]
    ring
  linarith

/-- **The site bound** (paper, lines 1517–1518 and 1526): for a continuous `φ` with
`P = affineApprox R x₀ φ`, `r = affineRem R x₀ φ`, a continuous `u` with oscillation at most `O`
between `supp D` and `B(x₀, R)`, `D ≥ 0` supported in `B(x₀, LR)`, and a probability density
`ρ` supported in `B(x₀, R)`, with `w = φ + u`:
`∫ D w² ≤ 5 m ((∫ w ρ)² + 4L² (R|∇P|)² + O²) + 5 (m ‖ρ‖_p + ‖D‖_p) (∫_{LB} |r|^{2Q})^{1/Q}`. -/
theorem site_bound {γ : ℝ} (hγ : 0 < γ) {φ u D ρ : Plane → ℝ} (hφ : Continuous φ)
    (hu : Continuous u) {x₀ : Plane} {R L O : ℝ} (hL : 1 ≤ L)
    (hD0 : ∀ y, 0 ≤ D y) (hDsupp : ∀ y, D y ≠ 0 → y ∈ ball x₀ (L * R))
    (hDp : MemLp D (ENNReal.ofReal (p γ)) volume) (hDi : Integrable D)
    (hρ0 : ∀ y, 0 ≤ ρ y) (hρ1 : ∫ y, ρ y = 1) (hρsupp : ∀ y, ρ y ≠ 0 → y ∈ ball x₀ R)
    (hρp : MemLp ρ (ENNReal.ofReal (p γ)) volume)
    (hO : ∀ y, D y ≠ 0 → ∀ z ∈ ball x₀ R, |u y - u z| ≤ O) :
    ∫ y, D y * (φ y + u y) ^ 2 ≤
      5 * (∫ y, D y) * ((∫ y, (φ y + u y) * ρ y) ^ 2 +
          4 * L ^ 2 * (R * ‖fderiv ℝ (smoothOp R φ) x₀‖) ^ 2 + O ^ 2) +
        5 * ((∫ y, D y) * (∫ y, ρ y ^ p γ) ^ (1 / p γ) + (∫ y, D y ^ p γ) ^ (1 / p γ)) *
          (∫ y in ball x₀ (L * R), |affineRem R x₀ φ y| ^ (2 * Q γ)) ^ (1 / Q γ) := by
  set ℓ := fderiv ℝ (smoothOp R φ) x₀
  set P : Plane → ℝ := affineApprox R x₀ φ
  set r : Plane → ℝ := affineRem R x₀ φ
  set E := ball x₀ (L * R)
  have hρi : Integrable ρ := Integrable.of_integral_ne_zero (by rw [hρ1]; exact one_ne_zero)
  have hPc : Continuous P := continuous_const.add (ℓ.continuous.comp (continuous_id.sub
    continuous_const))
  have hrc : Continuous r := hφ.sub hPc
  have hφr : ∀ y, φ y = P y + r y := fun y => by simp only [r, affineRem, P]; ring
  have hρs : ∀ y, ρ y ≠ 0 → y ∈ closedBall x₀ R := fun y hy => ball_subset_closedBall (hρsupp y hy)
  have hDs : ∀ y, D y ≠ 0 → y ∈ closedBall x₀ (L * R) := fun y hy =>
    ball_subset_closedBall (hDsupp y hy)
  have hR : ∀ y, ρ y ≠ 0 → 0 < R := fun y hy => by
    have := hρsupp y hy; rw [mem_ball] at this; exact (dist_nonneg).trans_lt this
  have iP := integrable_mul_of_vanish hPc hρi hρs
  have ir := integrable_mul_of_vanish hrc hρi hρs
  have iu := integrable_mul_of_vanish hu hρi hρs
  set A := ∫ y, (φ y + u y) * ρ y
  set mP := ∫ y, P y * ρ y
  set mr := ∫ y, r y * ρ y
  set mu := ∫ y, u y * ρ y
  have hA : A = mP + mr + mu := by
    have iPr : Integrable fun y => P y * ρ y + r y * ρ y := iP.add ir
    simp only [A, mP, mr, mu]
    rw [← integral_add iP ir, ← integral_add iPr iu]
    congr 1; funext y; rw [hφr]; ring
  -- the pointwise bound on `supp D`
  have hpt : ∀ y, D y ≠ 0 →
      |φ y + u y| ≤ |A| + 2 * L * (R * ‖ℓ‖) + O + |r y| + |mr| := by
    intro y hy
    have hyb := hDsupp y hy
    rw [mem_ball] at hyb
    have hP : |P y - mP| ≤ 2 * L * (R * ‖ℓ‖) := by
      refine abs_sub_integral_mul_le hρ0 hρi hρ1 iP fun z hz => ?_
      have hzb := hρsupp z hz
      rw [mem_ball] at hzb
      have hR0 := hR z hz
      have e : P y - P z = ℓ (y - z) := by
        show smoothOp R φ x₀ + ℓ (y - x₀) - (smoothOp R φ x₀ + ℓ (z - x₀)) = ℓ (y - z)
        rw [show y - z = (y - x₀) - (z - x₀) by abel, map_sub ℓ (y - x₀) (z - x₀)]; ring
      rw [e]
      calc |ℓ (y - z)| = ‖ℓ (y - z)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖ℓ‖ * ‖y - z‖ := ℓ.le_opNorm _
        _ ≤ ‖ℓ‖ * (L * R + R) := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            calc ‖y - z‖ = dist y z := (dist_eq_norm _ _).symm
              _ ≤ dist y x₀ + dist z x₀ := dist_triangle_right _ _ _
              _ ≤ L * R + R := by linarith
        _ ≤ ‖ℓ‖ * (2 * L * R) := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            nlinarith
        _ = 2 * L * (R * ‖ℓ‖) := by ring
    have hU : |u y - mu| ≤ O :=
      abs_sub_integral_mul_le hρ0 hρi hρ1 iu fun z hz => hO y hy z (hρsupp z hz)
    have e : φ y + u y = A + (P y - mP) + (r y - mr) + (u y - mu) := by
      rw [hA, hφr]; ring
    rw [e]
    calc |A + (P y - mP) + (r y - mr) + (u y - mu)|
        ≤ |A| + |P y - mP| + |r y - mr| + |u y - mu| := by
          refine (abs_add_le _ _).trans ?_
          gcongr
          refine (abs_add_le _ _).trans ?_
          gcongr
          exact abs_add_le _ _
      _ ≤ |A| + 2 * L * (R * ‖ℓ‖) + (|r y| + |mr|) + O := by
          gcongr
          exact abs_sub _ _
      _ = |A| + 2 * L * (R * ‖ℓ‖) + O + |r y| + |mr| := by ring
  -- integrate against `D`
  set K₀ := A ^ 2 + 4 * L ^ 2 * (R * ‖ℓ‖) ^ 2 + O ^ 2 + mr ^ 2
  have hDr : Integrable fun y => D y * r y ^ 2 := by
    have := integrable_mul_of_vanish (F := fun y => r y ^ 2) (hrc.pow 2) hDi hDs
    simpa only [mul_comm] using this
  have hmain : ∫ y, D y * (φ y + u y) ^ 2 ≤ 5 * K₀ * (∫ y, D y) + 5 * ∫ y, D y * r y ^ 2 := by
    have hint : Integrable fun y => 5 * K₀ * D y + 5 * (D y * r y ^ 2) :=
      (hDi.const_mul _).add (hDr.const_mul _)
    calc ∫ y, D y * (φ y + u y) ^ 2 ≤ ∫ y, (5 * K₀ * D y + 5 * (D y * r y ^ 2)) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun y =>
            mul_nonneg (hD0 y) (sq_nonneg _)) hint (Eventually.of_forall fun y => ?_)
          simp only
          by_cases hy : D y = 0
          · rw [hy]; simp
          have h1 := hpt y hy
          have h2 : (φ y + u y) ^ 2 ≤ 5 * (K₀ + r y ^ 2) := by
            calc (φ y + u y) ^ 2 = |φ y + u y| ^ 2 := (sq_abs _).symm
              _ ≤ (|A| + 2 * L * (R * ‖ℓ‖) + O + |r y| + |mr|) ^ 2 :=
                  pow_le_pow_left₀ (abs_nonneg _) h1 2
              _ ≤ 5 * (|A| ^ 2 + (2 * L * (R * ‖ℓ‖)) ^ 2 + O ^ 2 + |r y| ^ 2 + |mr| ^ 2) :=
                  sq_add5_le _ _ _ _ _
              _ = 5 * (K₀ + r y ^ 2) := by simp only [K₀, sq_abs]; ring
          calc D y * (φ y + u y) ^ 2 ≤ D y * (5 * (K₀ + r y ^ 2)) :=
                mul_le_mul_of_nonneg_left h2 (hD0 y)
            _ = 5 * K₀ * D y + 5 * (D y * r y ^ 2) := by ring
      _ = 5 * K₀ * (∫ y, D y) + 5 * ∫ y, D y * r y ^ 2 := by
          rw [integral_add (hDi.const_mul _) (hDr.const_mul _), integral_const_mul,
            integral_const_mul]
  -- Hölder for the remainders
  have hrE : IntegrableOn (fun y => |r y| ^ (2 * Q γ)) E := by
    have hcont : Continuous fun y => |r y| ^ (2 * Q γ) :=
      (continuous_abs.comp hrc).rpow_const fun _ => Or.inr (by
        have := LTFixedRank.Exps.Q_pos hγ; positivity)
    exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall x₀ (L * R))).mono_set
      ball_subset_closedBall
  have hrm : AEStronglyMeasurable r (volume.restrict E) := hrc.aestronglyMeasurable
  set X := (∫ y in E, |r y| ^ (2 * Q γ)) ^ (1 / Q γ)
  have hρE : ∀ y, ρ y ≠ 0 → y ∈ E := fun y hy => by
    have := hρsupp y hy
    rw [mem_ball] at this ⊢
    have hR0 := hR y hy
    nlinarith
  have hDX : ∫ y, D y * r y ^ 2 ≤ (∫ y, D y ^ p γ) ^ (1 / p γ) * X :=
    integral_mul_sq_le hγ hD0 hDsupp hDp hrm hrE
  have hρX : ∫ y, ρ y * r y ^ 2 ≤ (∫ y, ρ y ^ p γ) ^ (1 / p γ) * X :=
    integral_mul_sq_le hγ hρ0 hρE hρp hrm hrE
  have hr2ρ : Integrable fun y => ρ y * r y ^ 2 := by
    have := integrable_mul_of_vanish (F := fun y => r y ^ 2) (hrc.pow 2) hρi hρs
    simpa only [mul_comm] using this
  have hmr : mr ^ 2 ≤ (∫ y, ρ y ^ p γ) ^ (1 / p γ) * X :=
    (sq_integral_mul_le hρ0 hρi hρ1 ir hr2ρ).trans hρX
  have hm0 : 0 ≤ ∫ y, D y := integral_nonneg hD0
  calc ∫ y, D y * (φ y + u y) ^ 2 ≤ 5 * K₀ * (∫ y, D y) + 5 * ∫ y, D y * r y ^ 2 := hmain
    _ ≤ 5 * (A ^ 2 + 4 * L ^ 2 * (R * ‖ℓ‖) ^ 2 + O ^ 2 + (∫ y, ρ y ^ p γ) ^ (1 / p γ) * X) *
          (∫ y, D y) + 5 * ((∫ y, D y ^ p γ) ^ (1 / p γ) * X) := by
        have hK : K₀ ≤ A ^ 2 + 4 * L ^ 2 * (R * ‖ℓ‖) ^ 2 + O ^ 2 +
            (∫ y, ρ y ^ p γ) ^ (1 / p γ) * X := by simp only [K₀]; linarith
        exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) hm0) (by linarith)
    _ = _ := by ring
