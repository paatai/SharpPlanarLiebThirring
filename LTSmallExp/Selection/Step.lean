import LTSmallExp.Selection.State
import LTSmallExp.Selection.Extract
import LTSmallExp.Selection.Step.Build

/-!
# One selection step (paper, lines 1984–1998)

Given the current residual `R` and a bounded compactly supported potential `X ≥ R` with
`𝒫(R) > 0`, `𝒟(X, R) ≤ √τ 𝒫(R)` and `M_∞(X) ≥ (1 - εa) 𝒫(X)` (the output of the master
inequality), one step produces a new generation satisfying `GenOK`.

## Proof (blueprint, §6)
* `(extract)` on `X` gives templates `F_j` with template centres `c_j`.
* `E_j = min(F_j, R)`; since `F_j^p - min(F_j, R)^p ≤ X^p - R^p` and the supports are disjoint,
  `∑ 𝒟(F_j, E_j) ≤ 𝒟(X, R)`; candidates with `𝒟(F_j, E_j) > ε_J t_j^r` are discarded.
* Recentre at `x_j` with `E_j(x_j) > 0` (then `|x_j - c_j| ≤ e^{-b/g}/t_j` and the slower
  separation is `≥ 3B₀ - 2 ≥ a₀ J`).
* `R_out = R - ∑ E_j` has `𝒫(R_out) ≤ e^{-J/11} 𝒫(R)` and `m = ∑ t_j^r ≥ 𝒫(R)/2`; the local
  discrepancy is `≤ 2ε_J t_j^r` because `B(x_j, 3K/t_j) ⊂ B(c_j, B₀/(2t_j))`.
* Exclusions: candidates with `𝒫(R_out 1_{B(x_j, 5T/t_j)}) > δ t_j^r/4`; by a greedy choice of
  disjoint disks and dyadic packing they carry `≤ e^{-J/12} m`.
* `(cut)` with `a₀ = 1/5000`, `b₀ = 1/12` selects the new generation.
-/

open MeasureTheory Metric Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Selection

open LTFixedRank.Exps (p r)

/-- **One selection step** (paper, lines 1984–1998). For radius exponents `b` below the `b₁` of
`(extract)`, small tolerances `ν`, every `c₀ > 0` and `M ≥ 0` there is a constant `C` (that of
`(cut)`) such that for small `g`, uniformly in `R` and `X`, a new generation satisfying `GenOK`
exists. -/
theorem step : ∃ b₁ : ℝ, 0 < b₁ ∧ ∀ b : ℝ, 0 < b → b < b₁ → ∃ νₑ : ℝ, 0 < νₑ ∧
    ∀ ν : ℝ, 0 < ν → ν < νₑ → ∀ c₀ : ℝ, 0 < c₀ → ∀ M : ℝ, 0 ≤ M → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ g in 𝓝[>] 0, ∀ R X : Plane → ℝ, IsPot g R → 0 < price g R → (∀ y, R y ≤ X y) →
      IsPot g X → BddAbove (Set.range X) → HasCompactSupport X →
      priceDist g X R ≤ Real.sqrt (Scales.τ g) * price g R →
      ENNReal.ofReal ((1 - εa g) * price g X) ≤ momentSum ⊤ g X →
      ∃ G : Gen, GenOK g ν b c₀ C M R G := by
  obtain ⟨b₁, hb₁, hext⟩ := extract
  refine ⟨b₁, hb₁, fun b hb hbb => ?_⟩
  obtain ⟨νₑ, hνₑ, hext⟩ := hext b hb hbb
  refine ⟨νₑ, hνₑ, fun ν hν hνν c₀ _ M hM => ?_⟩
  obtain ⟨C, hC, g₀, hg₀, hcut⟩ := cut a₀_pos b₀_pos hM
  refine ⟨C, hC, ?_⟩
  filter_upwards [hext ν hν hνν, OneStep.eventually_scales c₀, Ioo_mem_nhdsGT hg₀]
    with g hext ⟨hg0, hsc⟩ hg
  intro R X hR hRpos hRX hX hXb hXc hdist hmom
  have hpX : 0 < price g X := hRpos.trans_le
    (price_mono hg0 hR.nonneg hX.memLp hX.nonneg hRX hR.measurable.aestronglyMeasurable)
  obtain ⟨n, F, c, t, ht, htmp, hFX, hdisj, hsepc, hmass, -, hloc⟩ :=
    hext X hX hXb hXc hpX hmom
  exact OneStep.build hg0 hb hsc (hcut g hg.1 hg.2) hR hRpos hRX hX hdist ht htmp hFX hdisj
    hsepc hmass hloc

end LTSmallExp.Selection
