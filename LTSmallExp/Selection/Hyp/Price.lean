import LTSmallExp.Selection.Structure
import LTSmallExp.Selection.Stability
import LTSmallExp.Selection.Hyp.Price.Numeric

/-!
# The hypotheses of Section 7: templates, poles and prices (parts (i), (ii))

For the configuration `config g β V s` of a good state (paper, lines 2000–2036): the template
bounds and the outer price of the cores `C_i`, the closeness of the actual poles `p_i` to the
recorded momenta `t_i`, the price of the inner pieces `D_j`, and positivity of the poles.

## Proofs (blueprint, §7)
* On `K_i` the profiles of the other sites are `≤ C e^{-1/g} t_i²`, so `C_i` differs from the
  piece `E_i` of its generation by price `≤ e^{-J/11} t_i^r`: the local discrepancy
  (`GenOK.dist_R`) and the material inherited from slower older disks, counted by dyadic
  packing. Hence `𝒫(|C_i - F_i|) ≤ e^{-J/12} t_i^r` by `GenOK.dist_F`, and likewise
  `𝒫(|Y_i - F_i|) ≤ e^{-J/12} t_i^r` since the tail `σ_i` is a profile remainder.
* Template bounds: `templateBounds_stable` (tolerance `2ν₆ ≤ ν`, radius exponent `β < b`, price
  up to three; `C_i` is supported in `B(x_i, e^{-β/g}/t_i)` and `|x_i - c_i| ≤ e^{-b/g}/t_i`).
* Outer price: outside `B(x_i, e^{-3β/g}/t_i)` the piece `E_i` vanishes (`5β < b`), so the price
  of `C_i` there is at most `𝒫(|C_i - E_i|) ≤ e^{-J/11} t_i^r ≤ δ t_i^r` (`K ≪ J`).
* Poles: `pole_stable` with `𝒫(|Y_i - F_i|) ≤ e^{-J/12} t_i^r` gives `p_i > 0` and
  `|log(p_i/t_i)| ≤ e^{-J/36} ≤ e^{-10⁻⁵ J}`.
* Inner pieces: `D_j = W 1_{E_j}` with `E_j` outside all cores; there the profiles of slower
  sites and the residual material of generation `j` are of price `≤ e^{-J/11} t_j^r`.
-/

open MeasureTheory Metric Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Selection

open LTFixedRank.Exps (p r)
open LTFixedRank (rescale)

variable {b ν₆ β ν c₀ C M : ℝ}

/-- For small `g` the wells `Y_i` of a good state have positive pole within `e^{-J/36}` of `t_i`
in logarithm (`pole_stable` with `𝒫(|Y_i - F_i|) ≤ e^{-J/12} t_i^r`). -/
theorem HypEst.eventually_pole (hβ : 0 < β) (hβb : 5 * β < b) :
    ∀ᶠ g in 𝓝[>] 0, ∀ (V : Plane → ℝ) (s : List Gen), IsPot g V → Good g ν₆ b c₀ C M V s →
      ∀ i : Site s, 0 < (config g β V s).pl g i ∧
        |Real.log ((config g β V s).pl g i / i.t)| ≤ Real.exp (-(1 / 12 * Scales.J g) / 3) := by
  filter_upwards [HypEst.eventually_scaleOK hβ hβb, HypEst.eventually_numOK c₀,
    pole_stable (1 / 12) (by norm_num)] with g hsc hn hpole
  intro V s hV hs i
  have hti := HypEst.Good.t_pos hs i
  have hP : price g (fun y => |(config g β V s).Y g i y - i.F y|) ≤
      Real.exp (-(1 / 12 * Scales.J g)) * i.t ^ r g :=
    (HypEst.Good.price_abs_Y_sub_F_le hs hsc hV i).trans
      (mul_le_mul_of_nonneg_right (hn.coef_YF hsc.J_pos) (Real.rpow_nonneg hti.le _))
  exact hpole ν₆ b i.t ((s.get i.1).c i.2.1) i.F ((config g β V s).Y g i) hti
    (HypEst.Good.template hs i) (HypEst.isPot_Y hV i) hP

-- The field lemmas share one signature; not every field uses every hypothesis.
set_option linter.unusedVariables false

theorem hyp_template (hβ : 0 < β) (hβb : 5 * β < b) (hν₆ : 0 < ν₆) (hν : 2 * ν₆ ≤ ν)
    (hc₀ : 0 < c₀) :
    ∀ᶠ g in 𝓝[>] 0, ∀ (V : Plane → ℝ) (s : List Gen),
      IsPot g V → BddAbove (Set.range V) → HasCompactSupport V → Good g ν₆ b c₀ C M V s →
      ∀ i, TemplateBounds g ν β 3
        (rescale ((config g β V s).t i) ((config g β V s).x i) ((config g β V s).C g i)) := by
  filter_upwards [HypEst.eventually_scaleOK hβ hβb, HypEst.eventually_numOK c₀,
    templateBounds_stable β b hβ (by linarith) ν₆ hν₆ (1 / 12) (by norm_num)]
    with g hsc hn hstab
  intro V s hV _ _ hs i
  have hti := HypEst.Good.t_pos hs i
  have hP : price g (fun y => |(config g β V s).C g i y - i.F y|) ≤
      Real.exp (-(1 / 12 * Scales.J g)) * i.t ^ r g :=
    (HypEst.Good.price_abs_C_sub_F_le hs hsc hV i).trans
      (mul_le_mul_of_nonneg_right (hn.coef_CF hsc.J_pos) (Real.rpow_nonneg hti.le _))
  have hcen : dist i.x ((s.get i.1).c i.2.1) ≤ 2 * Real.exp (-b / g) / i.t :=
    ((HypEst.Good.ok hs i).center i.2.1).trans
      (div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-b / g)]) hti.le)
  have hsupp : ∀ y, (config g β V s).C g i y ≠ 0 → dist y i.x < Real.exp (-β / g) / i.t := by
    intro y hy
    rw [HypEst.C_eq] at hy
    by_cases hyc : y ∈ core g β s i
    · exact mem_ball.1 hyc.1.1
    · exact absurd (Set.indicator_of_notMem hyc _) hy
  exact (hstab i.t ((s.get i.1).c i.2.1) i.x i.F ((config g β V s).C g i) hti
    (HypEst.Good.template hs i) (HypEst.isPot_C hV i) hcen hsupp hP).mono hν le_rfl le_rfl
      hsc.g_pos

theorem hyp_outer_price (hβ : 0 < β) (hβb : 5 * β < b) (hν₆ : 0 < ν₆) (hν : 2 * ν₆ ≤ ν)
    (hc₀ : 0 < c₀) :
    ∀ᶠ g in 𝓝[>] 0, ∀ (V : Plane → ℝ) (s : List Gen),
      IsPot g V → BddAbove (Set.range V) → HasCompactSupport V → Good g ν₆ b c₀ C M V s →
      ∀ i, priceOn g ((config g β V s).C g i)
        {y | Real.exp (-(3 * β) / g) / (config g β V s).t i < dist y ((config g β V s).x i)} ≤
          Scales.δ c₀ g * (config g β V s).t i ^ r g := by
  filter_upwards [HypEst.eventually_scaleOK hβ hβb, HypEst.eventually_numOK c₀] with g hsc hn
  intro V s hV _ _ hs i
  have hti := HypEst.Good.t_pos hs i
  have hC0 := (HypEst.isPot_C (β := β) hV i).nonneg
  show priceOn g ((config g β V s).C g i)
      {y | Real.exp (-(3 * β) / g) / i.t < dist y i.x} ≤ Scales.δ c₀ g * i.t ^ r g
  have hEm : MeasurableSet {y : Plane | Real.exp (-(3 * β) / g) / i.t < dist y i.x} :=
    measurableSet_lt measurable_const (measurable_id.dist measurable_const)
  have hpt : ∀ y, {y : Plane | Real.exp (-(3 * β) / g) / i.t < dist y i.x}.indicator
      (fun y => (config g β V s).C g i y ^ p g) y ≤ HypEst.coreDom g β V s i y := by
    intro y
    by_cases hy : y ∈ {y : Plane | Real.exp (-(3 * β) / g) / i.t < dist y i.x}
    · rw [Set.indicator_of_mem hy]
      have hE0 : i.E y = 0 := by
        by_contra hne
        have hd := HypEst.Good.E_support hs i hne
        have h2 : 2 * Real.exp (-b / g) / i.t ≤ Real.exp (-(3 * β) / g) / i.t :=
          div_le_div_of_nonneg_right (hsc.bβ.le.trans hsc.exp4_le3) hti.le
        exact absurd hy (not_lt.2 (hd.trans h2))
      have h := HypEst.Good.abs_C_sub_E_rpow_le hs hsc i y
      rwa [hE0, sub_zero, abs_of_nonneg (hC0 y)] at h
    · rw [Set.indicator_of_notMem hy]
      exact HypEst.Good.coreDom_nonneg hs hsc i y
  rw [priceOn_eq, ← integral_indicator hEm]
  refine le_trans (mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
    (Eventually.of_forall fun y => Set.indicator_nonneg
      (fun y _ => Real.rpow_nonneg (hC0 y) _) y)
    (HypEst.Good.integrable_coreDom hs hsc hV i) (Eventually.of_forall hpt)) (L1_nonneg g)) ?_
  refine (HypEst.Good.integral_coreDom_le hs hsc hV i).trans
    (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hti.le _))
  have := hn.coef_core
  have := hn.delta
  have := Real.exp_pos (-(1 / 11 * Scales.J g))
  linarith

theorem hyp_pole_close (hβ : 0 < β) (hβb : 5 * β < b) (hν₆ : 0 < ν₆) (hν : 2 * ν₆ ≤ ν)
    (hc₀ : 0 < c₀) :
    ∀ᶠ g in 𝓝[>] 0, ∀ (V : Plane → ℝ) (s : List Gen),
      IsPot g V → BddAbove (Set.range V) → HasCompactSupport V → Good g ν₆ b c₀ C M V s →
      ∀ i, |Real.log ((config g β V s).pl g i / (config g β V s).t i)| ≤
        Real.exp (-(1 / 100000 * Scales.J g)) := by
  filter_upwards [HypEst.eventually_pole (ν₆ := ν₆) (c₀ := c₀) (C := C) (M := M) hβ hβb,
    HypEst.eventually_scaleOK hβ hβb] with g hpole hsc
  intro V s hV _ _ hs i
  refine (hpole V s hV hs i).2.trans (Real.exp_le_exp.2 ?_)
  have := hsc.J_pos
  linarith

theorem hyp_inner_price (hβ : 0 < β) (hβb : 5 * β < b) (hν₆ : 0 < ν₆) (hν : 2 * ν₆ ≤ ν)
    (hc₀ : 0 < c₀) :
    ∀ᶠ g in 𝓝[>] 0, ∀ (V : Plane → ℝ) (s : List Gen),
      IsPot g V → BddAbove (Set.range V) → HasCompactSupport V → Good g ν₆ b c₀ C M V s →
      ∀ j, price g ((config g β V s).D g j) ≤
        Real.exp (-(1 / 100000 * Scales.J g)) * (config g β V s).t j ^ r g := by
  filter_upwards [HypEst.eventually_scaleOK hβ hβb, HypEst.eventually_numOK c₀] with g hsc hn
  intro V s hV _ _ hs j
  have htj := HypEst.Good.t_pos hs j
  refine (HypEst.Good.price_D_le hs hsc hV j).trans
    (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg htj.le _))
  refine hn.coef_D.trans (Real.exp_le_exp.2 ?_)
  have := hsc.J_pos
  linarith

theorem hyp_pl_pos (hβ : 0 < β) (hβb : 5 * β < b) (hν₆ : 0 < ν₆) (hν : 2 * ν₆ ≤ ν)
    (hc₀ : 0 < c₀) :
    ∀ᶠ g in 𝓝[>] 0, ∀ (V : Plane → ℝ) (s : List Gen),
      IsPot g V → BddAbove (Set.range V) → HasCompactSupport V → Good g ν₆ b c₀ C M V s →
      ∀ i, 0 < (config g β V s).pl g i := by
  filter_upwards [HypEst.eventually_pole (ν₆ := ν₆) (c₀ := c₀) (C := C) (M := M) hβ hβb]
    with g hpole
  intro V s hV _ _ hs i
  exact (hpole V s hV hs i).1

end LTSmallExp.Selection
