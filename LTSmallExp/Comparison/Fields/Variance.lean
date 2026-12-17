import LTSmallExp.Comparison.Fields.Variance.Defs
import LTSmallExp.Comparison.Fields.Variance.Tails
import LTSmallExp.Comparison.Fields.Variance.ConfigTails
import LTSmallExp.Comparison.Fields.Variance.ConfigVariance
import LTSmallExp.Comparison.Fields.Variance.Sites

/-!
# Simultaneous estimates on overlapping disks (paper, Section 8, lines 1250–1270)

(Blueprint: `docs/blueprint/comparison.md`, §4.4.) For the fast sites `j` of a band, with core
densities `μ_j⁰`, core means `A_j w = ∫ w dμ_j⁰` and the unions of disks
`Ω_l = ⋃_{fast} B(x_j, 10(l+2)/a_j)`, the paper states (lines 1258–1264), for `w = u − v` with
`(−Δ + k²)u = s` on the fast unit disks `B(x_j, 1/a_j)`,

* (variance) `g Σ_fast Var_{μ_j⁰} w ≤ ε'‖v‖²_{H¹} + e^{-c/g}(‖∇u‖²_{L²(Ω₀)} + Σ|A_j w|² + 𝒯)`,
* (tails) `Σ_fast ∫ σ_j |w|² ≤ e^{-c/g}(Σ|A_j w|² + Σ_{l≥0} e^{-9000 l} ‖∇w‖²_{L²(Ω_l)})`,

where either `s = 0` and `𝒯 = 0`, or `|s| ≤ e^{-1/(3g)} Σ_active |c_i| e^{-100|y-x_i|}` on the fast
unit disks and `𝒯 = Σ |c_i|² ∫_{Ω₀} e^{-80|y-x_i|} dy` (lines 1266–1269). They pay for the fast
neutral parts and the fast tails in (realform) (lines 1531–1553); the core means and the unions
of disks (`Ω_*` included) are shared with (very) (lines 1508–1528).

## Definitions (`Variance/Defs.lean`)
* `siteDisks s x a L = ⋃_{j ∈ s} B(x_j, L/a_j)`: the fast unit disks (`L = 1`), `Ω_l`
  (`L = 10(l+2)`), and `Ω_*` (the sites of `s` with `a_j > 100K`, `L = 30K`).
* `coreMean ρ w = ∫ w ρ`, the core mean `A_j w` of an `H¹` field for `ρ = μ_j⁰`.
* `FastSites s g β C₁ x a ρ`: the hypotheses on a finite family of fast sites.
* `Config.sourceErr`: the error `𝒯` of a configuration.

## Statements (`Variance/Defs.lean`)
* `VarianceSitesStatement`, `TailsSitesStatement`: (variance) and (tails) for a family of fast
  sites satisfying `FastSites`.
* `VarianceStatement`, `TailsStatement`: the paper's forms for the fast sites of the band `κ` of
  a configuration with `Config.Basic` and `Config.Hyp`.

## Proofs
* `variance_sites` (`Variance/Sites.lean`), by the alternative proof recorded in
  `docs/paper-gaps.md` (entry for lines 1343–1352), with `c = β`: the source is removed once by
  Lax–Milgram (`Variance/Source.lean`); on each core
  `Var(u − v) ≤ 4 Var(r_j(u − n)) + 4 Var(r_j(v − n)) + 2δ_j² |∇(φ_R * (u − v))(x_j)|²`; the second
  term is summed by (A2) and the third by (A3), both on `H¹` (`Variance/AffineH1.lean`); the
  homogeneous part `u − n` is estimated at the scale `r_j = dist(x_j, ℝ² ∖ U)` by interior
  regularity (`Variance/Interior.lean`, `Variance/Homogeneous.lean`) and summed with the overlap
  bound (`Variance/Overlap.lean`). The sites are grouped with the momenta `2a_j` and
  `h = N log 2`, `N = ⌈β/(4g log 2)⌉`.
* `tails_sites` (`Variance/Tails.lean`): annuli `l ≤ a_j|y − x_j| < l + 1` around each site, the
  affine approximation at `h = log 2` with (A1) and (A3), extension to `H¹` by density
  (`Variance/Density.lean`), and summation over `l`; `c = 1/2`.
* `tails` (`Variance/ConfigTails.lean`): for small `g` the fast sites of a band form a family of
  fast sites with radius exponent `β/2` (`Config.fastSites`), and the assigned tails satisfy the
  bound of `TailsSitesStatement` (`Config.tail_le_fast`); then `tails_sites` applies.
* `variance` (`Variance/ConfigVariance.lean`) from `variance_sites`: the neutral variance bound
  `g Var_{μ_j⁰} φ ≤ (ν/2π) ‖∇φ‖²` (`mul_coreVar_dens_le`, from `neutral_variance_le` for the
  template of the core, the invariance of the variance and of the Dirichlet integral under
  translations and dilations, and `∫C_j ≥ 2πg`), so `ν₀ = min(1/2, 2πν₁)`; and the source term
  `k⁻² ∫_U s² ≤ 4 P e^{-2/(3g)} 𝒯` by Cauchy–Schwarz and the packing of the active centers
  (`Config.integral_src_sq_le`).

## Formal readings
* Units. All quantities are invariant under dilations: `g Var`, `A_j`, `‖∇·‖²` on unions of
  disks of native radii, `∫ σ_j |w|²` and `k⁻² ∫ s²`. The site statements hold for any family in
  any units, with `a_j` the native momenta. The configuration statements are in physical units
  for an arbitrary band `κ`, with `a_j = p_j` (`Config.pl`); the paper's band units are `κ = 1`.
  In physical units the fast unit disks are `B(x_j, 1/p_j)`, the native annuli are
  `l ≤ p_j|y - x_j| < l + 1`, `k` ranges over `k ≥ κ/2`, the bound on `s` carries `κ²` and the
  exponents `κ|y - x_i|`, and `𝒯` carries `κ²`.
* Fields are real elements of `H1` (the real form; a complex field is treated through its real
  and imaginary parts), and `Var_{μ_j⁰} w = coreVar μ_j⁰ w`.
* The equation `(−Δ + k²)u = s` on the fast unit disks is read weakly on their union `U`:
  `⟪∇u, ∇φ⟫ + k² ⟪u, φ⟫ = ∫ s φ` for every test function `φ` supported in `U` (equivalent to
  the equation on each disk by a partition of unity).
* `‖v‖²_{H¹}` is replaced by the smaller `‖∇v‖²`.
* In `VarianceSitesStatement` the source enters through `k⁻² ∫_U s²`, with the coefficient `ε'`,
  and every `k > 0` is allowed. `VarianceStatement` derives the paper's term `e^{-c/g} 𝒯` from
  the pointwise bound on `s`; the case `s = 0`, `𝒯 = 0` is `c = 0`.
* "for any sufficiently small fixed `ε' > 0`" is read as: for every `ε' > 0` there are `ν₀` and
  `c`. "Take the template tolerance sufficiently small" is read as `ν ≤ ν₀`, where `ν` bounds the
  neutral variance `g Var_{μ_j⁰} φ ≤ ν ‖∇φ‖²` of test functions in `VarianceSitesStatement` (a
  consequence of the template bounds, `neutral_variance_le`), and is the tolerance of
  `Config.Hyp` in `VarianceStatement`.
* The supports of the core densities lie within `e^{-β/g}/a_j` of `x_j` (the paper's `b'`), and
  `‖μ_j⁰‖_p ≤ C₁ a_j^{2/Q}` is the native `L^p` bound (B1) (`eLpNorm_dens_le`). The centers of
  fast sites satisfy `max(a_i, a_j)|x_i − x_j| ≥ 2`, so that the disks `B_j` of each group of the
  affine approximation are disjoint. The tails satisfy
  `σ_j ≤ 4 e^{-1/g} a_j² e^{-10⁴ a_j |y - x_j|}`, which follows from the profile bound
  `σ_j ≤ e^{-1/g} t_j² e^{-10⁵ t_j |y - x_j|}` when `a_j/2 ≤ t_j ≤ 2 a_j`.
* The constants `c` (and `ν₀`) depend only on the parameters quantified before them; the
  threshold for `g` is uniform in `ν ≤ ν₀`, in the family of sites and in the fields.
-/

open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank AffineApprox

theorem variance_sites : VarianceSitesStatement :=
  variance_sites_proof

theorem tails_sites : TailsSitesStatement :=
  tails_sites_proof

theorem variance : VarianceStatement :=
  variance_of_variance_sites variance_sites

theorem tails : TailsStatement :=
  tails_of_tails_sites tails_sites

end LTSmallExp.Comparison
