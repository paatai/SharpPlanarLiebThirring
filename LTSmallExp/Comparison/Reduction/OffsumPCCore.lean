import LTSmallExp.Comparison.Reduction.OffsumPCCoreAux

/-!
# Section 10: (offsum), the slow receivers of a configuration: a moderate point of a core

(paper, lines 1737–1775.) Let `y` be a point of the support of the core `C_j` of the receiver `j`
with `V(y)^g ≤ C₁ p_j^r`. Since the profiles lie below `V` on `{W > 0}`, every profile satisfies
`H_i(y)^g ≤ C₁ p_j^r` there. Then
`Γ_j(y) ≤ e^{−c dK} (p_j^r e_j + Σ_{p_i > p_j, s_ij ≤ 4d} p_j^r L(v_ij)²)`:

* `a = p_i/p_j ≤ 3`: `L(q_ij|y − x_i|)² ≤ C d⁻¹ e^{−dv_ij} L(v_ij)²` (microscopic radius of the
  core and `q_ij ≥ e^d p_j`), with `v_ij ≥ cK` by the separation. Pairs with `s_ij ≤ 4d` are
  summed directly; the others through (gain) and the packing of the comparable senders.
* `a > 3` (`p_j` units, `t = a|y − x_i|`): `L(q_ij|y − x_i|)² ≤ C e^{−t} L(v_ij)²` and `t ≥ K/2`.
  For `s ≤ C_*/g`, `a^r ≤ e^{2C_*}` and dyadic packing finish the bound. For `s > C_*/g`, the
  profile bound `H_i(y)^g ≤ C₁ p_j^r` forces `t ≥ cs`, which absorbs `a^r = e^{rs}`.

The proof (`OffsumPCCoreAux`) gives `c = 1/100`, with `C_* = max(log(eC₁), 0) + 1`.
-/

open MeasureTheory Set Metric Filter Topology

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank.Exps (r)

namespace OffsumPC

/-- **The receiving weight at a moderate point of a core** (lines 1737–1775). The point `y` lies
within `1/(K t_j)` of `x_j` (the core radius is `e^{−β/g}/t_j`), at distance at least
`K/(2 max(t_i, t_j))` from every other center (`sep_core` and `sep_center` of (i) with the core
radius), and the profiles at `y` satisfy `H_i(y)^g ≤ C₁ p_j^r`. -/
theorem eventually_recvWeight_core_le {cw C₁ : ℝ} (hcw : 0 < cw) (hC₁ : 0 < C₁) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (p t : ι → ℝ) (x : ι → Plane)
      (e : ι → ℝ), RecvHyp g cw p t x e → ∀ (j : ι) (y : Plane),
        t j * dist y (x j) ≤ 1 / Scales.K g →
        (∀ i, i ≠ j → Scales.K g / (2 * max (t i) (t j)) ≤ dist y (x i)) →
        (∀ i, profile g (t i) (x i) y ^ g ≤ C₁ * p j ^ r g) →
        OffsumP.recvWeight g (Scales.d₀' g) p x j y ≤
          Real.exp (-(c * Scales.d₀' g * Scales.K g)) *
            OffsumP.recvShare g (Scales.d₀' g) p x e j := by
  refine ⟨1 / 100, by norm_num, ?_⟩
  filter_upwards [eventually_coreNum hcw (le_max_right (1 + Real.log C₁) 0)] with g hn
  intro ι _ p t x e h j y hc hf hpr
  rw [show -(1 / 100 * Scales.d₀' g * Scales.K g) = -(Scales.d₀' g * Scales.K g / 100) by ring]
  exact recvWeight_core_le_of_coreNum hcw hC₁ hn h hc hf hpr

end OffsumPC

end LTSmallExp.Comparison
