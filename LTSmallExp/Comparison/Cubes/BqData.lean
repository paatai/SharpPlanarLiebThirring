import LTSmallExp.Comparison.Cubes.BqFields

/-!
# The band data read by (cubes) for `c ↦ B_q U`

(paper, lines 1376–1416.) `BandSites.BqData κc C` collects what the estimate of the columns
`B_q u_k(z)` reads of a band, with one constant `C`:

* the site vectors (`VecHyp`), `0 < g ≤ 1/2` and `d ≤ 1/25`;
* the band-unit field bounds of the active sites (`SiteFieldBounds` with constant `C`);
* the poles `k₁(Ŷ_i) > 0` and the marks `|log k₁(Ŷ_i)| ≤ 2d` of the active sites, so that the
  decay rates `Re e^z` of the fields on the band rectangle and the poles `k₁(Ŷ_i)` of the pole
  fields lie in `[9/10, 11/10]`;
* the separation `|x̂_i − x̂_j| ≥ 1/2` of the band-unit centres of distinct active sites;
* the retained fast weight `q` in band units measurable, nonnegative and bounded, the fast weight
  `q_F = g Σ_{fast} μ_j` in physical units measurable, nonnegative, bounded and integrable, and
  `q ≤ q̂_F`, the band-unit `q_F`.

`e_i = E_κ(u_i^*)` of `BandSites.eBand` is the response energy for `q_F`; the competitors built on
its near-minimizers (`CubesBq.exists_test_bandEnergy_le`) read the bounds of `q_F`, and `q ≤ q̂_F`
compares their costs with `e_i`.
-/

open MeasureTheory

noncomputable section

namespace LTSmallExp.Comparison

namespace BandSites

variable {ι : Type*} [Fintype ι] (S : BandSites ι)

/-- **The band data of (cubes) for `c ↦ B_q U`**, with the constants `κc` of the site vectors and
the constant `C` of the field bounds. -/
structure BqData (κc : BandConsts) (C : ℝ) : Prop where
  vec : S.VecHyp κc
  g_pos : 0 < S.g
  g_le : S.g ≤ 1 / 2
  d_le : Scales.d₀' S.g ≤ 1 / 25
  fields : ∀ i ∈ S.active, S.SiteFieldBounds κc vec i C
  pole_pos : ∀ i ∈ S.active, 0 < pole (S.bs (S.Y i))
  mark : ∀ i ∈ S.active, |Real.log (pole (S.bs (S.Y i)))| ≤ 2 * Scales.d₀' S.g
  sep : ∀ i ∈ S.active, ∀ j ∈ S.active, i ≠ j → 1 / 2 ≤ dist (S.xb i) (S.xb j)
  qb_meas : Measurable S.qb
  qb_nonneg : ∀ y, 0 ≤ S.qb y
  qb_bdd : BddAbove (Set.range S.qb)
  qF_meas : Measurable (fastWeight S.g S.C S.fast)
  qF_nonneg : ∀ y, 0 ≤ fastWeight S.g S.C S.fast y
  qF_bdd : BddAbove (Set.range (fastWeight S.g S.C S.fast))
  qF_int : Integrable (fastWeight S.g S.C S.fast)
  qb_le : ∀ y, S.qb y ≤ S.bs (fastWeight S.g S.C S.fast) y

end BandSites

end LTSmallExp.Comparison
