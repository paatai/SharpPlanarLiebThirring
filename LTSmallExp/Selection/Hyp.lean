import LTSmallExp.Selection.Hyp.Geometry
import LTSmallExp.Selection.Hyp.Siblings
import LTSmallExp.Selection.Hyp.Price

/-!
# The hypotheses of Section 7 for the configuration of a state (paper, lines 2000–2036)

For a good state, the configuration `config g β V s` satisfies `Config.Basic`, the hypotheses
(i)–(iii) of Section 7 with constant `c = 10⁻⁵`, radius exponent `β` (`5β < b`), tolerance
`ν ≥ 2ν₆` and `δ = e^{-c₀ K}`, and `𝔅 = bdry g s` dominates `e^{-20} ∑_{L_i<T} t_i^r e^{-2L_i}`.

## Proof (blueprint, §7)
* Structure: the residual decreases along the generations and vanishes on older marked disks;
  `x_j` lies where the residual of its generation is positive, hence off all older marked disks
  (`|x_j - x_l| ≥ 2K/t_l`); `supp E_j ⊂ B(x_j, 2e^{-b/g}/t_j) ⊂ K_j`.
* Siblings of a site `i` (unselected candidates of its generation whose piece meets
  `B(x_i, 2T/t_i)`): arrows from `i`, hence by closure `t_j ≤ e^{1/T'} t_i`, and
  `t_j ≥ a₀ J t_i/(3T)`; mutually `a₀J/(2t_i)`-separated; at distance `≥ (L_i + 10)/t_i`.
  On `B(x_i, 2T/t_i)`, `R ≤ R_out + ∑_{siblings} E_j`, with `R_out` of price `≤ δ t_i^r/4` there.
* Separation (i): within a generation by `a₀ J`; across generations by the marked disks and the
  definition of the cores.
* Ownership (ii): by the definition of the inner sets.
* On `K_i` the profiles of the other sites are `≤ C e^{-1/g} t_i²`, so `C_i` differs from `E_i`
  by price `≤ e^{-J/11} t_i^r` (local discrepancy, and the inherited material of slower older
  disks, counted by dyadic packing); likewise `𝒫(D_j) ≤ e^{-J/11} t_j^r`.
* Template, pole: `𝒫(|Y_i - F_i|) ≤ e^{-J/12} t_i^r` and template stability.
* `𝔅`: a site with `L_i < T` has an unselected arrow target at slow distance `L_i + 10`.
-/

open MeasureTheory Metric Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Selection

open LTFixedRank.Exps (p r)

/-- **The hypotheses of Section 7** (paper, lines 2000–2036) for the configuration of a good
state, uniformly in `V` and in the state, with `c = 10⁻⁵`. -/
theorem hyp {b ν₆ β ν c₀ C M : ℝ} (hβ : 0 < β) (hβb : 5 * β < b) (hν₆ : 0 < ν₆)
    (hν : 2 * ν₆ ≤ ν) (hc₀ : 0 < c₀) :
    ∀ᶠ g in 𝓝[>] 0, ∀ (V : Plane → ℝ) (s : List Gen),
      IsPot g V → BddAbove (Set.range V) → HasCompactSupport V →
      Good g ν₆ b c₀ C M V s →
      (config g β V s).Basic g ∧ (config g β V s).Hyp g (1 / 100000) β ν c₀ ∧
        (config g β V s).BoundaryBound g (bdry g s) ∧ ∀ i, 0 < (config g β V s).pl g i := by
  filter_upwards [hyp_basic hβ hβb hν₆ hν hc₀, hyp_template hβ hβb hν₆ hν hc₀,
    hyp_outer_price hβ hβb hν₆ hν hc₀, hyp_pole_close hβ hβb hν₆ hν hc₀,
    hyp_sep_center hβ hβb hν₆ hν hc₀, hyp_sep_core hβ hβb hν₆ hν hc₀,
    hyp_inner_support hβ hβb hν₆ hν hc₀, hyp_inner_price hβ hβb hν₆ hν hc₀,
    hyp_R_zero hβ hβb hν₆ hν hc₀, hyp_inner_owner hβ hβb hν₆ hν hc₀,
    hyp_inner_center hβ hβb hν₆ hν hc₀, hyp_aper_ge hβ hβb hν₆ hν hc₀,
    hyp_aper_le hβ hβb hν₆ hν hc₀, hyp_R_aperture hβ hβb hν₆ hν hc₀,
    hyp_siblings hβ hβb hν₆ hν hc₀, hyp_boundary hβ hβb hν₆ hν hc₀,
    hyp_pl_pos hβ hβb hν₆ hν hc₀] with g h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ h₁₅ h₁₆ h₁₇
    V s hV hVb hVc hs
  exact ⟨h₁ V s hV hVb hVc hs,
    ⟨h₂ V s hV hVb hVc hs, h₃ V s hV hVb hVc hs, h₄ V s hV hVb hVc hs, h₅ V s hV hVb hVc hs,
      h₆ V s hV hVb hVc hs, h₇ V s hV hVb hVc hs, h₈ V s hV hVb hVc hs, h₉ V s hV hVb hVc hs,
      h₁₀ V s hV hVb hVc hs, h₁₁ V s hV hVb hVc hs, h₁₂ V s hV hVb hVc hs,
      h₁₃ V s hV hVb hVc hs, h₁₄ V s hV hVb hVc hs, h₁₅ V s hV hVb hVc hs⟩,
    h₁₆ V s hV hVb hVc hs, h₁₇ V s hV hVb hVc hs⟩

end LTSmallExp.Selection
