import LTSmallExp.Comparison.Reduction.CompactCoupling
import LTSmallExp.Comparison.Reduction.BandOffsumPairHyp
import LTSmallExp.Comparison.Cubes.Densities

/-!
# Section 9: the site data read by (cubes) for `𝒰`

`BandSites.CubesHyp S κc ν β M` collects what the proof of (cubes) for the matrix `𝒰` reads
from the sites of a band `S`, besides the band-unit field bounds of the active sites
(`BandSites.SiteFieldBounds`):

* the site vectors of the native wells (`VecHyp`) and the site hypotheses of every site in
  physical units;
* the poles `p_i = k₁(Y_i)` and the active and fast sets by their marks `log a_i = log(p_i/κ)`;
* the `1/2`-separation of the active centers in band units;
* the hypotheses of `Cubes.local_estimate` for the band-unit densities `μ_j = dens Ĉ_j` of the
  fast cores, with the band-unit momenta `a_j`: measurable, nonnegative and bounded, of mass one,
  supported in `B(κx_j, 1/a_j)`, and `‖μ_j‖_{1+g} ≤ M a_j^{2g/(1+g)}`.

`Config.eventually_bandSites_cubesHyp` and `CompactConfig.eventually_bandSites_cubesHyp` state
these hypotheses for the bands of configurations and of compact configurations, with
`M = M₀ g^{−M₀}`.
-/

open MeasureTheory Set Filter Topology Metric

noncomputable section

namespace LTSmallExp.Comparison

namespace BandSites

variable {ι : Type*} [Fintype ι] (S : BandSites ι)

/-- The hypotheses of (cubes) for `𝒰` on the sites of a band. -/
structure CubesHyp (κc : BandConsts) (ν β M : ℝ) : Prop where
  vec : S.VecHyp κc
  site : ∀ i, SiteHyp S.g ν β (S.t i) (S.x i) (S.C i) (S.σ i)
  pl_eq : ∀ i, S.pl i = pole (S.Y i)
  mem_active : ∀ i, i ∈ S.active ↔ |Real.log (S.a i)| ≤ 2 * Scales.d₀' S.g
  mem_fast : ∀ i, i ∈ S.fast ↔ 2 * Scales.d₀' S.g < Real.log (S.a i)
  sep : ∀ i ∈ S.active, ∀ j ∈ S.active, i ≠ j → 1 / 2 ≤ dist (S.xb i) (S.xb j)
  dens_meas : ∀ j ∈ S.fast, Measurable (dens (S.bs (S.C j)))
  dens_nonneg : ∀ j ∈ S.fast, ∀ y, 0 ≤ dens (S.bs (S.C j)) y
  dens_bdd : ∀ j ∈ S.fast, ∃ b, ∀ y, dens (S.bs (S.C j)) y ≤ b
  lintegral_dens : ∀ j ∈ S.fast, ∫⁻ y, ENNReal.ofReal (dens (S.bs (S.C j)) y) = 1
  dens_supp : ∀ j ∈ S.fast, ∀ y, dens (S.bs (S.C j)) y ≠ 0 → dist y (S.xb j) < 1 / S.a j
  eLpNorm_dens_le : ∀ j ∈ S.fast,
    eLpNorm (dens (S.bs (S.C j))) (ENNReal.ofReal (1 + S.g)) volume ≤
      ENNReal.ofReal (M * S.a j ^ (2 * S.g / (1 + S.g)))

end BandSites

/-- The bands of a configuration satisfy the hypotheses of (cubes) for `𝒰`. -/
theorem Config.eventually_bandSites_cubesHyp : ∀ c β : ℝ, 0 < c → 0 < β →
    ∀ κc : BandConsts, 0 < κc.ρ → κc.ρ ≤ 1 → 0 < κc.cξ → 0 < κc.Cξ →
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ ν c₀ CZ : ℝ, 0 < ν → ν ≤ 1 / 2 → 0 < c₀ → 0 ≤ CZ →
    ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g →
      cfg.Hyp g c β ν c₀ → cfg.SiteVecs g κc → ∀ n : ℤ,
        (cfg.bandSites g c₀ CZ β n).CubesHyp κc ν β (M₀ * g ^ (-M₀)) := by
  intro c β hc hβ κc _ _ _ _
  obtain ⟨M₀, hM₀, hD⟩ := Cubes.coreDens_pairHyp
  refine ⟨M₀, hM₀, fun ν c₀ CZ hν hν2 hc₀ hCZ => ?_⟩
  filter_upwards [Config.eventually_bandSites_pairHyp c β ν c₀ CZ hc hβ hν hν2 hc₀ hCZ κc,
    hD β hβ, Ioo_mem_nhdsGT one_pos] with g hP hDg hg
  intro ι _ cfg hb hh hsv n
  have hp := hP ι cfg hb hh hsv n
  have hd := hDg ν hν2 _ κc rfl hp
  exact ⟨hp.vec, hp.site, hp.pl_eq, Cubes.mem_active_config cfg g c₀ CZ β n,
    Cubes.mem_fast_config cfg g c₀ CZ β n, Cubes.sep_of_pairHyp hp hg.1 hg.2,
    fun j _ => (hd j).1, fun j _ => (hd j).2.1,
    fun j _ => Cubes.dens_bdd_config cfg g c₀ CZ β n hb j, fun j _ => (hd j).2.2.1,
    fun j _ => (hd j).2.2.2.1, fun j _ => (hd j).2.2.2.2⟩

/-- The bands of a compact configuration satisfy the hypotheses of (cubes) for `𝒰`. -/
theorem CompactConfig.eventually_bandSites_cubesHyp : ∀ β : ℝ, 0 < β →
    ∀ κc : BandConsts, 0 < κc.ρ → κc.ρ ≤ 1 → 0 < κc.cξ → 0 < κc.Cξ →
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ ν : ℝ, 0 < ν → ν ≤ 1 / 2 →
    ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (cc : CompactConfig ι), cc.Hyp g β ν →
      cc.SiteVecs g κc → ∀ n : ℤ, (cc.bandSites g n).CubesHyp κc ν β (M₀ * g ^ (-M₀)) := by
  intro β hβ κc _ _ _ _
  obtain ⟨M₀, hM₀, hD⟩ := Cubes.coreDens_pairHyp
  refine ⟨M₀, hM₀, fun ν hν hν2 => ?_⟩
  filter_upwards [CompactConfig.eventually_bandSites_pairHyp β ν hβ hν hν2 κc, hD β hβ,
    Ioo_mem_nhdsGT one_pos] with g hP hDg hg
  intro ι _ cc hh hsv n
  have hp := hP ι cc hh hsv n
  have hd := hDg ν hν2 _ κc rfl hp
  exact ⟨hp.vec, hp.site, hp.pl_eq, Cubes.mem_active_compact cc g n,
    Cubes.mem_fast_compact cc g n, Cubes.sep_of_pairHyp hp hg.1 hg.2,
    fun j _ => (hd j).1, fun j _ => (hd j).2.1, fun j _ => Cubes.dens_bdd_compact cc g n hh j,
    fun j _ => (hd j).2.2.1, fun j _ => (hd j).2.2.2.1, fun j _ => (hd j).2.2.2.2⟩

end LTSmallExp.Comparison
