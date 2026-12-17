import LTSmallExp.Comparison.Reduction.Inner
import LTSmallExp.Comparison.Reduction.InnerPointSquares

/-!
# Reduction to the active sites: the pointwise bound of the inner weights (paper, Section 9, line 1469)

For an active site `i` of the band `n` (`|log(p_i/κ_n)| ≤ 2d`) the weight
`I_i = ∫D_m (log²(1/γ) e^{-t/4} + (1 + β/γ)² 1_{t ≤ γ^{10}})`, `t = p_i|y - x_i|`
(`Config.innerWeight`), satisfies `I_i ≤ e^{-c′J}` "by unit squares" (line 1469).

## Statements
* `inner_point : InnerPointStatement` (`Reduction/Inner.lean`).

## Proof
In band units (`y ↦ κ_n y`) the weight is `∫ D_m^{band}(y) f(a_i|y - κ_n x_i|) dy` with
`a_i = p_i/κ_n ∈ [e^{-2d}, e^{2d}]` and `D_m^{band} = Config.innerMidBand`. On each lattice unit
square `Q`, Hölder with `p = 1 + γ` and the price of `D_m` per unit square
(`InnerMidPriceStatement`, `‖D_m^{band}‖_{L^p(Q)} ≤ e^{-cJ}`) bound the contribution of `Q` by
`e^{-cJ} sup_Q f`. Summing over the squares, `Σ_Q sup_Q e^{-a_i|y - κ_n x_i|/4} ≤ C`, and the ball
`t ≤ γ^{10}` meets at most four squares; the factors `log²(1/γ)` and `(1 + β/γ)²` are absorbed
by `e^{-cJ/2}` since `J ≫ log(1/γ)`. The lattice estimate and the change of variables are in
`Reduction/InnerPointSquares.lean`.
-/

open MeasureTheory Filter Topology

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank.Exps (p)

/-- **(inner)**, the pointwise bound (paper, line 1469). -/
theorem inner_point : InnerPointStatement := by
  intro c hc
  obtain ⟨c₁, hc₁, hprice⟩ := innerMid_price c hc
  refine ⟨c₁ / 2, by positivity, fun β ν c₀ hβ => ?_⟩
  have hC₀ : 0 < 32 * Real.pi * Real.exp 8 * (1 + (1 + β) ^ 2) := by positivity
  filter_upwards [hprice β ν c₀, Selection.eventually_exp_neg_le (a := 50 / 1000) (c := c₁ / 2)
      (C := (32 * Real.pi * Real.exp 8 * (1 + (1 + β) ^ 2))⁻¹) (N := 2) (by norm_num)
      (by positivity) (inv_pos.2 hC₀),
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with g hpr hexp hg
  obtain ⟨hg0, hg1⟩ := hg
  intro ι _ cfg hb h n i hi
  have hκ : 0 < bandMom g n := Real.exp_pos _
  have hpos : 0 < cfg.pl g i := cfg.pl_pos hg0 hb h i
  have ha : 0 < cfg.pl g i / bandMom g n := div_pos hpos hκ
  have hd1 : Scales.d₀' g ≤ 1 := Real.rpow_le_one hg0.le (by linarith) (by norm_num)
  -- `a_i = p_i/κ_n ∈ [e^{-2}, 8]`
  have hact : |Real.log (cfg.pl g i / bandMom g n)| ≤ 2 * Scales.d₀' g := (cfg.mem_active).1 hi
  have hlog := abs_le.1 hact
  have he2 : Real.exp 2 ≤ 8 := by
    have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h := Real.exp_one_lt_d9.le
    rw [e]
    exact (mul_le_mul h h (Real.exp_pos 1).le (by norm_num)).trans (by norm_num)
  have ha8 : cfg.pl g i / bandMom g n ≤ 8 :=
    ((Real.log_le_iff_le_exp ha).1 hlog.2).trans ((Real.exp_le_exp.2 (by linarith)).trans he2)
  have hae : Real.exp (-2) ≤ cfg.pl g i / bandMom g n :=
    (Real.exp_le_exp.2 (by linarith)).trans ((Real.le_log_iff_exp_le ha).1 hlog.1)
  -- Hölder by unit squares, in band units
  have hq : 1 < p g := by show 1 < 1 + g; linarith
  have hYm : Measurable (cfg.innerMidBand g n) := by
    have hX : Measurable (cfg.innerMid g n) :=
      Finset.measurable_sum _ fun j _ => cfg.measurable_D g hb j
    have hs : Measurable fun y : Plane => (0 : Plane) + (bandMom g n)⁻¹ • y := by fun_prop
    exact (hX.comp hs).const_mul _
  have hI := (InnerPoint.ofReal_innerWeight_le cfg g β n i).trans
    (InnerPoint.lintegral_mul_le hq (Real.exp_pos _).le hYm.aestronglyMeasurable
      (hpr ι cfg hb h n) ha (by positivity : (0 : ℝ) ≤ g ^ 10) (sq_nonneg (Real.log (1 / g)))
      (sq_nonneg (1 + β / g)) (bandMom g n • cfg.x i))
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hI
  refine hI.trans ?_
  -- the constants
  have hexp' : Real.exp (-(c₁ / 2 * Scales.J g)) ≤
      (32 * Real.pi * Real.exp 8 * (1 + (1 + β) ^ 2))⁻¹ * g ^ 2 := by
    have h2 : Real.exp (-(c₁ / 2 * Scales.J g)) ≤
        (32 * Real.pi * Real.exp 8 * (1 + (1 + β) ^ 2))⁻¹ * g ^ (2 : ℝ) := hexp
    rwa [Real.rpow_two] at h2
  have hE2 : Real.exp (-(c₁ * Scales.J g)) =
      Real.exp (-(c₁ / 2 * Scales.J g)) * Real.exp (-(c₁ / 2 * Scales.J g)) := by
    rw [← Real.exp_add]
    ring_nf
  calc _ ≤ Real.exp (-(c₁ * Scales.J g)) *
        (32 * Real.pi * Real.exp 8 * (1 + (1 + β) ^ 2) * (g ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left (InnerPoint.bracket_le hg0 hg1 hβ ha8 hae) (Real.exp_pos _).le
    _ ≤ Real.exp (-(c₁ / 2 * Scales.J g)) *
          ((32 * Real.pi * Real.exp 8 * (1 + (1 + β) ^ 2))⁻¹ * g ^ 2) *
          (32 * Real.pi * Real.exp 8 * (1 + (1 + β) ^ 2) * (g ^ 2)⁻¹) := by
        rw [hE2]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp' (Real.exp_pos _).le)
          (by positivity)
    _ = Real.exp (-(c₁ / 2 * Scales.J g)) *
          (((32 * Real.pi * Real.exp 8 * (1 + (1 + β) ^ 2))⁻¹ *
            (32 * Real.pi * Real.exp 8 * (1 + (1 + β) ^ 2))) * (g ^ 2 * (g ^ 2)⁻¹)) := by ring
    _ = Real.exp (-(c₁ / 2 * Scales.J g)) := by
        rw [inv_mul_cancel₀ hC₀.ne', mul_inv_cancel₀ (by positivity), one_mul, mul_one]

end LTSmallExp.Comparison
