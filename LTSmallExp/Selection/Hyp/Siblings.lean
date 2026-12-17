import LTSmallExp.Selection.Hyp.Siblings.Bounds

/-!
# The hypotheses of Section 7: the residual near a site (part (iii))

For the configuration `config g β V s` of a good state (paper, lines 2000–2036): the price of the
residual in the aperture disk `V_i⁺`, and the siblings of a site with the diffuse bound for the
residual in `B(x_i, 2T/t_i)`.

## Proofs (blueprint, §7)
Let `i` be a site of generation `k`, `R^{(k)}` the residual at the creation of generation `k`
and `R^{(k)}_out = R^{(k)} - Σ_j E_j` (all candidates `j` of generation `k`). By
`Good.resid_add_sum_le`, the residual `R` of the state satisfies
`R ≤ R^{(k)}_out + Σ_{j ∉ Sel_k} E_j`, and `GenOK.outer` bounds the price of `R^{(k)}_out` on
`B(x_i, 5T/t_i)` by `δ t_i^r/4`.
* Siblings: the unselected candidates `j` of generation `k` whose piece `E_j` meets
  `B(x_i, 2T/t_i)`, with `(y_s, τ_s) = (x_j, t_j)`. Since `supp E_j ⊂ B(x_j, 2e^{-b/g}/t_j)`,
  the separation `min(t_i, t_j) |x_i - x_j| ≥ a₀ J` gives `t_j ≥ a₀ J t_i/(4T)`; hence these are
  arrows `i → j`, so `t_j ≤ e^{1/T'} t_i` by the closure of the cut (`GenOK.closed`); they are
  mutually `a₀ J/(3 t_i)`-separated; and `t_i |x_i - x_j| ≥ L_i + 10` by the definition of the
  aperture. Outside the disks `B(x_j, e^{-4β/g}/t_j)` the pieces `E_j` vanish (`5β < b`), so
  `R ≤ Rd := R^{(k)}_out 1_{B(x_i, 2T/t_i)}` there.
* Aperture: on `V_i⁺ = B(x_i, (L_i + 1)/t_i)` no unselected piece of generation `k` is present:
  such a piece would lie within `4/t_i` of its centre `x_j` (as `t_j ≥ a₀ J t_i/(4T)`), while
  `t_i |x_i - x_j| ≥ L_i + 10`. Hence `R ≤ R^{(k)}_out` there.
-/

open MeasureTheory Metric Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Selection

open LTFixedRank.Exps (p r)

variable {b ν₆ β ν c₀ C M : ℝ}

set_option linter.unusedVariables false

theorem hyp_R_aperture (hβ : 0 < β) (hβb : 5 * β < b) (hν₆ : 0 < ν₆) (hν : 2 * ν₆ ≤ ν)
    (hc₀ : 0 < c₀) :
    ∀ᶠ g in 𝓝[>] 0, ∀ (V : Plane → ℝ) (s : List Gen),
      IsPot g V → BddAbove (Set.range V) → HasCompactSupport V → Good g ν₆ b c₀ C M V s →
      ∀ i, priceOn g ((config g β V s).R g) ((config g β V s).Vp i) ≤
        Scales.δ c₀ g * (config g β V s).t i ^ r g := by
  filter_upwards [HypEst.eventually_scaleOK hβ hβb,
    HypEst.eventually_sibScale (b := b) (by linarith)] with g hsc hsib
  intro V s hV _ _ hs i
  rw [config_R]
  exact HypEst.Good.priceOn_aperture_le hs hsc hsib hV i

theorem hyp_siblings (hβ : 0 < β) (hβb : 5 * β < b) (hν₆ : 0 < ν₆) (hν : 2 * ν₆ ≤ ν)
    (hc₀ : 0 < c₀) :
    ∀ᶠ g in 𝓝[>] 0, ∀ (V : Plane → ℝ) (s : List Gen),
      IsPot g V → BddAbove (Set.range V) → HasCompactSupport V → Good g ν₆ b c₀ C M V s →
      ∀ i, ∃ sib : Finset (Plane × ℝ), ∃ Rd : Plane → ℝ,
        IsPot g Rd ∧ price g Rd ≤ Scales.δ c₀ g * (config g β V s).t i ^ r g ∧
        (∀ y, dist y ((config g β V s).x i) < 2 * Scales.T₀ g / (config g β V s).t i →
          (∀ z ∈ sib, Real.exp (-(4 * β) / g) / z.2 ≤ dist y z.1) →
            (config g β V s).R g y ≤ Rd y) ∧
        (∀ z ∈ sib, 1 / 100000 * Scales.J g * (config g β V s).t i / Scales.T₀ g ≤ z.2 ∧
          z.2 ≤ Real.exp (1 / (5 * Scales.T₀ g)) * (config g β V s).t i) ∧
        (∀ z ∈ sib, ∀ z' ∈ sib, z ≠ z' →
          1 / 100000 * Scales.J g / (config g β V s).t i ≤ dist z.1 z'.1) ∧
        (∀ z ∈ sib, (if (config g β V s).aper i < Scales.T₀ g then (config g β V s).aper i + 10
          else Scales.T₀ g) / (config g β V s).t i ≤ dist z.1 ((config g β V s).x i)) := by
  filter_upwards [HypEst.eventually_scaleOK hβ hβb,
    HypEst.eventually_sibScale (b := b) (by linarith)] with g hsc hsib
  intro V s hV _ _ hs i
  have hg := hsc.g_pos
  have hti := HypEst.Good.t_pos hs i
  have hT := hsib.T_ge
  refine ⟨HypEst.sibSet g s i,
    (ball i.x (2 * Scales.T₀ g / i.t)).indicator (HypEst.outerResid g V s i),
    (HypEst.Good.isPot_outerResid hs hg hV i).indicator measurableSet_ball, ?_, ?_,
    fun z hz => ⟨HypEst.Good.sib_t_ge hs hsc hsib i hz, HypEst.Good.sib_t_le hs hsc hsib i hz⟩,
    fun z hz z' hz' hne => HypEst.Good.sib_sep hs hsc hsib i hz hz' hne,
    fun z hz => HypEst.Good.sib_aper hs i hz⟩
  · have h := HypEst.Good.price_indicator_outerResid_le hs hg hV i
      (ρ := 2 * Scales.T₀ g / i.t) (div_le_div_of_nonneg_right (by linarith) hti.le)
    have h0 : 0 ≤ Scales.δ c₀ g * i.t ^ r g :=
      mul_nonneg (by unfold Scales.δ; positivity) (Real.rpow_nonneg hti.le _)
    show price g ((ball i.x (2 * Scales.T₀ g / i.t)).indicator (HypEst.outerResid g V s i)) ≤
      Scales.δ c₀ g * i.t ^ r g
    linarith
  · intro y hy hfar
    change dist y i.x < 2 * Scales.T₀ g / i.t at hy
    rw [config_R, Set.indicator_of_mem (mem_ball.2 hy)]
    exact HypEst.Good.resid_le_outerResid_sib hs hsc i hy hfar

end LTSmallExp.Selection
