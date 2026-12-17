import LTSmallExp.Comparison.Reduction.BandCoupling

/-!
# Section 10: (offsum), the active pairs (lines 1713–1725)

The `Q` and `NᵀN` part of the band term `BandSites.offTerm` of (offsum). For distinct active
sites the entries are `|Q_kl(z)| ≤ 6C²L(Re(e^z) D_kl)` and
`‖N_{jk}(z)‖ ≤ 2π e^{−c'/g} C L(Re(e^z) D_jk)`, `D_kl = κ|x_k − x_l| ≥ K/2` (lines 1713–1717),
and the shell estimate of `Reduction/BandOffsumShell.lean` bounds one band by
`sup_z (‖Q(z)‖³_{𝔖_3} + ‖NᵀN(z)‖^{3/2}_{𝔖_{3/2}}) + Σ_k |(NᵀN)_kk(z_k)| ≤ e^{−K/16} Σ L(v_ij)²`,
the sum over ordered pairs `i ≠ j` of active sites, `v_ij = min(p_i, p_j)|x_i − x_j|`.

* `BandSites.PairHyp`: what these bounds read from a band.
* `BandSites.pairSum`: `Σ_{i ≠ j active} L(v_ij)²`.
* `BandSites.offQN`: the `Q` and `NᵀN` part of `offTerm`.
* `PairPartStatement`: the bound of one band.
* `PairHypStatement`, `CompactPairHypStatement`: the bands of a configuration and of a compact
  configuration satisfy `PairHyp`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison

namespace BandSites

variable {ι : Type*} [Fintype ι] (S : BandSites ι)

/-- What the bounds of the active pairs read from a band (lines 1111–1119, 1206–1207,
1713–1717): the site vectors, the site hypotheses of every site in physical units, bounded
band-unit densities, the poles `p_i` of the wells, the marks `|log a_i| ≤ 2d` of the active
sites, and band-unit distances `κ|x_i − x_j| ≥ K/2` of distinct active sites. -/
structure PairHyp (κc : BandConsts) (ν β : ℝ) : Prop where
  vec : S.VecHyp κc
  site : ∀ i, SiteHyp S.g ν β (S.t i) (S.x i) (S.C i) (S.σ i)
  dens_bdd : ∀ i, ∃ b, ∀ y, dens (S.bs (S.Y i)) y ≤ b
  pl_eq : ∀ i, S.pl i = pole (S.Y i)
  mark : ∀ i ∈ S.active, |Real.log (S.a i)| ≤ 2 * Scales.d₀' S.g
  sep : ∀ i ∈ S.active, ∀ j ∈ S.active, i ≠ j →
    Scales.K S.g / 2 ≤ S.κ * dist (S.x i) (S.x j)

open Classical in
/-- `Σ_{i ≠ j active} L(v_ij)²`, `v_ij = min(p_i, p_j)|x_i − x_j|`, over ordered pairs. -/
def pairSum : ℝ :=
  ∑ i ∈ S.active, ∑ j ∈ S.active, if i ≠ j then Lfun (vdist S.pl S.x i j) ^ 2 else 0

/-- The `Q` and `NᵀN` part of `offTerm`:
`sup_z (‖Q(z)‖³_{𝔖_3} + ‖NᵀN(z)‖^{3/2}_{𝔖_{3/2}}) + Σ_k |(NᵀN)_kk(z_k)|`. -/
def offQN (κc : BandConsts) : ℝ≥0∞ :=
  (⨆ z ∈ bandRect (Scales.d₀' S.g), ENNReal.ofReal (schattenPow 3 (S.Qm κc z) +
    schattenPow (3 / 2) (S.NtN κc z))) + ∑ k, ENNReal.ofReal ‖S.NtN κc (S.zmk k) k k‖

end BandSites

/-- **(offsum), the active pairs of one band** (lines 1713–1725): for small `g`, every band with
`PairHyp` has
`sup_z (‖Q(z)‖³_{𝔖_3} + ‖NᵀN(z)‖^{3/2}_{𝔖_{3/2}}) + Σ_k |(NᵀN)_kk(z_k)| ≤ e^{−K/16} Σ L(v_ij)²`,
the sum over ordered pairs `i ≠ j` of active sites. -/
def PairPartStatement : Prop :=
  ∀ β ν : ℝ, 0 < β → 0 < ν → ν ≤ 1 / 2 →
    ∀ κc : BandConsts, 0 < κc.ρ → κc.ρ ≤ 1 → 0 < κc.Cξ →
    ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (S : BandSites ι), S.g = g →
      S.PairHyp κc ν β →
        S.offQN κc ≤ ENNReal.ofReal (Real.exp (-(Scales.K g / 16)) * S.pairSum)

/-- **The bands of a configuration satisfy `PairHyp`** (lines 1111–1119, 1206–1207): the site
vectors, the site hypotheses, the bounded potential, `p_i = pole(C_i + σ_i)`, and the separation
of the centers with `t_j ≤ e^{1/10 + 2d} κ` for active `j`. -/
def PairHypStatement : Prop :=
  ∀ c β ν c₀ CZ : ℝ, 0 < c → 0 < β → 0 < ν → ν ≤ 1 / 2 → 0 < c₀ → 0 ≤ CZ →
    ∀ κc : BandConsts, ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (cfg : Config ι),
      cfg.Basic g → cfg.Hyp g c β ν c₀ → cfg.SiteVecs g κc →
        ∀ n : ℤ, (cfg.bandSites g c₀ CZ β n).PairHyp κc ν β

/-- **The bands of a compact configuration satisfy `PairHyp`** (lines 1111–1119, 1712): no tails,
`p_i = t_i`, the bounded potential, and the packing of the supports with `A ≫ K` and the centers
in the supports. -/
def CompactPairHypStatement : Prop :=
  ∀ β ν : ℝ, 0 < β → 0 < ν → ν ≤ 1 / 2 →
    ∀ κc : BandConsts, ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (cc : CompactConfig ι),
      cc.Hyp g β ν → cc.SiteVecs g κc → ∀ n : ℤ, (cc.bandSites g n).PairHyp κc ν β

end LTSmallExp.Comparison
