import LTSmallExp.Comparison.Reduction.BandDataHypDefs
import LTSmallExp.Comparison.Reduction.BandOffsumPCompactMain
import LTSmallExp.Comparison.Reduction.BandOffsumPConfig

/-!
# Section 10: (offsum), the slow receivers (lines 1737–1775)

The `PᵀP` part of the band term `BandSites.offTerm` of (offsum):
`Σ_ℓ κ^r (sup_z ‖PᵀP‖^{3/2}_{𝔖_{3/2}} + Σ_{|z_i| ≤ 11d/20} |(PᵀP)_ii(z_i)|) ≤ ε_d(G + D')`,
`ε_d = e^{−cdK}`, for configurations (`OffsumPStatement`) and compact configurations
(`CompactOffsumPStatement`, `D' = 0`).

The diagonal is needed only at the marks in the support of the band weight
`w(x) = e^{rx}χ₀(x/d)`, `supp χ₀ ⊂ (−11/20, 11/20)`, since it enters the trace expansion as
`Σ_i w(z_i) J'_ii(z_i)` (lines 1783–1790). There `Re k = a_i ≥ e^{−11d/20} ≥ e^{29d/20} a_j` for
every slow `j`, which is the gain of line 1740. At a mark `z_i` near `−2d` with a slow `j`,
`a_j/a_i` close to one, the diagonal is `|(PᵀP)_ii(z_i)| ≈ K₀(a_i D_ij)² ≈ L(v_ij)²`, which is
not `O(e^{−cdK} L(v_ij)²)`.
-/

open MeasureTheory Matrix Set Metric Filter Topology
open scoped InnerProductSpace ComplexConjugate ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L2 L2C)
open LTFixedRank.Exps (r)

/-- **(offsum), the slow receivers** (lines 1737–1775): the `PᵀP` terms of (offsum),
`Σ_ℓ κ^r (sup_z ‖PᵀP‖^{3/2}_{𝔖_{3/2}} + Σ_{|z_i| ≤ 11d/20} |(PᵀP)_ii(z_i)|) ≤ ε_d(G + D')`,
`ε_d = e^{−cdK}`, `G = Config.offG`, `D' = Config.Dprime`. -/
def OffsumPStatement : Prop :=
  ∀ c β : ℝ, 0 < c → 0 < β → ∀ κc : BandConsts, 0 < κc.ρ → κc.ρ ≤ 1 → 0 < κc.cξ → 0 < κc.Cξ →
    ∃ c' : ℝ, 0 < c' ∧ ∀ ν c₀ CZ : ℝ, 0 < ν → ν ≤ 1 / 2 → 0 < c₀ → 0 ≤ CZ →
    ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g →
      cfg.Hyp g c β ν c₀ → cfg.SiteVecs g κc →
        ∑' n : ℤ, ENNReal.ofReal (Real.exp (r g * (Scales.d₀' g * n))) *
            ((⨆ z ∈ bandRect (Scales.d₀' g),
                ENNReal.ofReal (schattenPow (3 / 2) ((cfg.bandSites g c₀ CZ β n).PtP κc z))) +
              ∑ k ∈ Finset.univ.filter fun k =>
                  |(cfg.bandSites g c₀ CZ β n).zmk k| ≤ 11 / 20 * Scales.d₀' g,
                ENNReal.ofReal ‖(cfg.bandSites g c₀ CZ β n).PtP κc
                  ((cfg.bandSites g c₀ CZ β n).zmk k) k k‖) ≤
          ENNReal.ofReal (Real.exp (-(c' * Scales.d₀' g * Scales.K g)) *
            (cfg.offG g κc + cfg.Dprime g))

/-- **(offsum), the slow receivers, compact case** (lines 1737–1775, 1712): `OffsumPStatement`
for the bands of a compact configuration, `G = CompactConfig.offG` and `D' = 0`. -/
def CompactOffsumPStatement : Prop :=
  ∀ β : ℝ, 0 < β → ∀ κc : BandConsts, 0 < κc.ρ → κc.ρ ≤ 1 → 0 < κc.cξ → 0 < κc.Cξ →
    ∃ c' : ℝ, 0 < c' ∧ ∀ ν : ℝ, 0 < ν → ν ≤ 1 / 2 →
    ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (cc : CompactConfig ι), cc.Hyp g β ν →
      cc.SiteVecs g κc →
        ∑' n : ℤ, ENNReal.ofReal (Real.exp (r g * (Scales.d₀' g * n))) *
            ((⨆ z ∈ bandRect (Scales.d₀' g),
                ENNReal.ofReal (schattenPow (3 / 2) ((cc.bandSites g n).PtP κc z))) +
              ∑ k ∈ Finset.univ.filter fun k =>
                  |(cc.bandSites g n).zmk k| ≤ 11 / 20 * Scales.d₀' g,
                ENNReal.ofReal ‖(cc.bandSites g n).PtP κc ((cc.bandSites g n).zmk k) k k‖) ≤
          ENNReal.ofReal (Real.exp (-(c' * Scales.d₀' g * Scales.K g)) * cc.offG g κc)

/-- **(offsum), the slow receivers** (lines 1737–1775). -/
theorem band_offsumP : OffsumPStatement := by
  exact Config.band_offsumP_main

/-- **(offsum), the slow receivers, compact case** (lines 1737–1775, 1712). -/
theorem CompactConfig.band_offsumP : CompactOffsumPStatement :=
  CompactConfig.offsumP_aux

end LTSmallExp.Comparison
