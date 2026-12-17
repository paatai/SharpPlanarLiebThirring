import LTSmallExp.Comparison.Reduction.BandDataHypDefs
import LTSmallExp.Comparison.Reduction.BandForms
import LTSmallExp.Comparison.Fields.SiteVecUniform
import LTSmallExp.Comparison.Reduction.BandBasicFields
import LTSmallExp.Comparison.Reduction.BandCoupling
import LTSmallExp.Comparison.Reduction.BandFastF
import LTSmallExp.Comparison.Reduction.BandSmallFinal
import LTSmallExp.Comparison.Reduction.BandDataFields
import LTSmallExp.Comparison.Reduction.CompactCoupling
import LTSmallExp.Comparison.Reduction.CompactBandDataHyp
import LTSmallExp.Comparison.Reduction.BandFastFDiagCompact
import LTSmallExp.Comparison.Reduction.BandFastFDiagConfig
import LTSmallExp.Comparison.Reduction.BandOffsumMain
import LTSmallExp.Comparison.Cubes.CubesCore
import LTSmallExp.Comparison.Cubes.BqBand

/-!
# Section 9: the band data satisfy the hypotheses of Section 10

(paper, lines 1531–1601 and 1707–1725.) Statements about the band data of
`Reduction/BandData.lean`, in the form in which the trace expansion (`TraceExp/Elimination.lean`)
and the final summation (`TraceExp/Assembly.lean`) consume them.

* `RealFormData.hyp_of_fields` (proved): `RealFormData.Hyp` from four groups of fields.
* `Config.bandData_basic`, `Config.bandData_analytic`, `Config.bandData_decay`: the groups;
  `Config.bandData_realform` (`Reduction/BandForms.lean`) the last field.
* `Config.bandData_hyp` (proved from the four): `D.Hyp Cu` for the band data.
* `Config.bandData_small`: `D.Small g₀ Kc Cs` for any thresholds, `g` small.
* `Config.siteVecs_exist` (proved from `exists_siteVector`, `Config.siteHyp`,
  `SiteHyp.rescale_self`) and its `β`-uniform form `siteVec_uniform`.
* (cubes) for `c ↦ B_q U`, (fastF), the lower bound for `F_ii`, (cubes) for `𝒰ᵀ𝒰`, (offsum)
  and the coupling asymptotics, in the consumed form: `band_cubesBq`, `band_fastF`,
  `band_Fdiag`, `band_cubes`, `band_offsum`, `band_coupling`.
* The compact case: `CompactConfig.bandData_hyp`, `CompactConfig.bandData_small`, and the
  analytic estimates `CompactConfig.band_cubesBq` (stated next to `band_cubesBq`),
  `CompactConfig.band_fastF`, `CompactConfig.band_Fdiag`, `CompactConfig.band_cubes`,
  `CompactConfig.band_offsum`, `CompactConfig.band_coupling`.

The definitions and the statements are in `Reduction/BandDataHypDefs.lean`.

## Design notes

### Where each field of `RealFormData.Hyp` comes from
* Scales (`g_pos` … `α_le`): `g = γ`, `d = d₀' = g^{.03}`, `T = T₀ = g^{−.058}`,
  `K = g^{−.039}`, `α = √(1 + τ/10)`; `T ≥ 10/d` for small `g`.
* `sep`, `R_zero`: (i)–(ii) of Section 7 through `Config.Hyp.sep_center` and `R = 0` on
  `U_i = B(x_i, K/t_i)`, with `κ/t_i ≥ 1/2` for active sites (`|log(p_i/κ)| ≤ 2d`,
  `|log(p_i/t_i)| ≤ e^{−cJ}`).
* `R_*`, `Z_*`: `Config.Basic` (the potential is bounded with compact support, `R ≤ V`), the
  definition of `Z_j`; `θ_*`: the definition of `θ`, `δ^{1/8} W_R ≤ 1/4` for small `g`.
* `Q_*`, `J₀_*`, `src_*`: the site vectors are holomorphic on `siteDisk ρ` around the native
  log-pole, which contains `z + log(κ/t_i)` for `z` in the band rectangle and `i` active
  (`|z − z_i| < 3d < ρ`); `G(e^{2z})` and `G_{k,q}` are holomorphic there (line 1585);
  symmetry is that of the bilinear pairings; reality is `conj_eq`; `Q_ii = 0` by definition.
* `decay`, `src_small`: lines 1594–1600 (`|G_{k,q}f_i| ≤ G_ρ|f_i|`, and `q = 0` within ten of
  `ℬ₀`, lines 1577–1578).
* `realform`: `Config.bandData_realform`.

### Constants
The quantifier order follows `BandSumStatement`: `c, β, ν, C_Z` first; then the site vector
constants (`ρ` absolute, `c_ξ, C_ξ` from `exists_siteVector`), the coefficient
`C_I ≥ C_{I,0}(c)(1 + C_ξ)²`, the constants `C, c` of `J₀` and `M₁`; then `M ≥ M₁` and
`c₀ > 0`; then `g` small. None of the constants of the construction depends on `M` or `c₀`.
-/

open MeasureTheory Matrix Set Metric Filter Topology
open scoped InnerProductSpace ComplexConjugate ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L2 L2C H1 toL2 negCount formIndex rescale besselK0 besselK1)
open LTFixedRank.Exps (r)

/-! ### Site vectors -/

/-- **Site vectors with a `β`-uniform bound** (lines 1222–1237). -/
theorem siteVec_uniform : SiteVecUniformStatement := by
  obtain ⟨ρ, Cξ, hρ, hCξ, h⟩ := exists_siteVector_uniform
  refine ⟨min ρ 1, Cξ, lt_min hρ one_pos, min_le_right _ _, hCξ, fun β hβ _ => ?_⟩
  obtain ⟨cξ, ν₀, hcξ, hν₀, h'⟩ := h β hβ
  refine ⟨cξ, ν₀, hcξ, hν₀, fun ν hν hνν c c₀ hc => ?_⟩
  filter_upwards [h' ν hν hνν, Config.siteHyp c β ν c₀ hc] with g hsv hsh
  intro ι _ cfg hb hh κc hρc hcc hCc i
  obtain ⟨sv⟩ := hsv 1 0 _ _ (hsh ι cfg hb hh i).rescale_self
  rw [hρc, hcc, hCc]
  exact ⟨sv.restrict (min_le_left _ _)⟩

/-! ### Analytic estimates in the consumed form -/

/-- **(cubes) for `c ↦ B_q U`** (lines 1376–1416). -/
theorem band_cubesBq : CubesBqStatement :=
  Config.cubesBq

/-- **(cubes) for `c ↦ B_q U`, compact case** (lines 1376–1416, 1712). -/
theorem CompactConfig.band_cubesBq : CompactCubesBqStatement :=
  CompactConfig.cubesBq

/-- **(fastF), norms** (lines 1576–1590). -/
theorem band_fastF : FastFStatement :=
  fastF_of_cubesBq band_cubesBq

/-- **(fastF), the diagonal** (lines 1583, 1591–1593). -/
theorem band_Fdiag : FDiagStatement :=
  Config.configFDiag

/-- **(cubes) for `𝒰`** (lines 1374–1384). -/
theorem band_cubes : CubesStatement :=
  cubes_main

/-- **(offsum)** (lines 1707–1775). -/
theorem band_offsum : OffsumStatement :=
  band_offsum_main

/-- **The coupling of a pair** (lines 1716–1725, 1866–1870). -/
theorem band_coupling : CouplingStatement :=
  band_coupling_aux

/-- **(fastF), norms, compact case** (lines 1576–1590, 1712). -/
theorem CompactConfig.band_fastF : CompactFastFStatement :=
  compactFastF_of_cubesBq CompactConfig.band_cubesBq

/-- **(fastF), the diagonal, compact case** (lines 1583, 1591–1593, 1712). -/
theorem CompactConfig.band_Fdiag : CompactFDiagStatement :=
  CompactConfig.compactFDiag

/-- **(cubes) for `𝒰`, compact case** (lines 1374–1384, 1712). -/
theorem CompactConfig.band_cubes : CompactCubesStatement :=
  compact_cubes_main

/-- **(offsum), compact case** (lines 1707–1775, 1712). -/
theorem CompactConfig.band_offsum : CompactOffsumStatement :=
  CompactConfig.band_offsum_main

/-- **The coupling of a pair, compact case** (lines 1716–1725, 1866–1870, 1712). -/
theorem CompactConfig.band_coupling : CompactCouplingStatement :=
  CompactConfig.band_coupling_main

/-! ### The fields for configurations -/

/-- **Scales, geometry and potentials of the band data** (lines 1201–1207, 1419, 1603–1606):
the fields `g_pos` … `θ_le`. -/
theorem Config.bandData_basic : ∀ c β ν c₀ CZ : ℝ, 0 < c → 0 < β → 0 < ν → ν ≤ 1 / 2 →
    0 < c₀ → 0 ≤ CZ → ∀ᶠ g in 𝓝[>] 0,
      ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g → cfg.Hyp g c β ν c₀ →
        ∀ (M : ℝ) (κc : BandConsts) (n : ℤ), (cfg.bandData g c₀ CZ β M κc n).BasicFields :=
  Config.eventually_bandData_basicFields

/-- **Analyticity of the band data** (lines 1241, 1450, 1559–1565, 1585): `Q`, `J₀` and the
sources `s_i^λ` are holomorphic on the band rectangle, complex symmetric, real on the real axis,
and `Q_ii = 0`. -/
theorem Config.bandData_analytic : ∀ c β ν c₀ CZ : ℝ, 0 < c → 0 < β → 0 < ν → ν ≤ 1 / 2 →
    0 < c₀ → 0 ≤ CZ → ∀ κc : BandConsts, 0 < κc.ρ → 0 < κc.cξ → 0 < κc.Cξ →
    ∀ M : ℝ, 1 ≤ M → ∀ᶠ g in 𝓝[>] 0,
      ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g → cfg.Hyp g c β ν c₀ →
        cfg.SiteVecs g κc → ∀ n : ℤ, (cfg.bandData g c₀ CZ β M κc n).AnalyticFields :=
  Config.bandData_analytic_main

/-- **Decay of the band data** (lines 1577–1578, 1594–1600): `‖u_i^λ‖_∞ + ‖∇u_i^λ‖₂ ≤ C L(ρD')`
on unit squares at distance `D' ≥ 5` (`|G_{k,q} f_i| ≤ G_ρ|f_i|`), and near `ℬ₀`, away from
the centers, the source is the tail of `f_i` (`q = 0` within ten of `ℬ₀`). -/
theorem Config.bandData_decay : ∀ c β : ℝ, 0 < c → 0 < β →
    ∀ κc : BandConsts, 0 < κc.ρ → κc.ρ ≤ 1 → 0 < κc.cξ → 0 < κc.Cξ → ∃ Cu : ℝ, 0 < Cu ∧
    ∀ ν c₀ CZ M : ℝ, 0 < ν → ν ≤ 1 / 2 → 0 < c₀ → 0 ≤ CZ → 1 ≤ M → ∀ᶠ g in 𝓝[>] 0,
      ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g → cfg.Hyp g c β ν c₀ →
        cfg.SiteVecs g κc → ∀ n : ℤ, (cfg.bandData g c₀ CZ β M κc n).DecayFields Cu :=
  Config.bandData_decay_main

/-- **The band data satisfy `RealFormData.Hyp`** (lines 1531–1601), from
`Config.bandData_basic`, `Config.bandData_analytic`, `Config.bandData_decay` and
`Config.bandData_realform`. -/
theorem Config.bandData_hyp : ∀ c : ℝ, 0 < c → ∃ CI₀ : ℝ, 0 < CI₀ ∧
    ∀ β : ℝ, 0 < β → ∃ ν₀ : ℝ, 0 < ν₀ ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∃ CZ₀ : ℝ, 0 ≤ CZ₀ ∧ ∀ CZ : ℝ, CZ₀ ≤ CZ →
    ∀ κc : BandConsts, 0 < κc.ρ → κc.ρ ≤ 1 → 0 < κc.cξ → 0 < κc.Cξ →
      CI₀ * (1 + κc.Cξ) ^ 2 ≤ κc.CI →
    ∃ CJ cJ M₁ Cu : ℝ, 0 < CJ ∧ 0 < cJ ∧ 0 < Cu ∧ ∀ c₀ M : ℝ, 0 < c₀ → M₁ ≤ M →
      ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g →
        cfg.Hyp g c β ν c₀ → cfg.SiteVecs g κc → ∀ n : ℤ,
          (cfg.bandData g c₀ CZ β M { κc with CJ := CJ, cJ := cJ } n).Hyp Cu := by
  intro c hc
  obtain ⟨CI₀, hCI₀, hrf⟩ := Config.bandData_realform c hc
  refine ⟨CI₀, hCI₀, fun β hβ => ?_⟩
  obtain ⟨ν₁, hν₁, hrf1⟩ := hrf β hβ
  refine ⟨min ν₁ (1 / 2), lt_min hν₁ one_half_pos, fun ν hν hνν => ?_⟩
  have hν1 : ν ≤ ν₁ := hνν.trans (min_le_left _ _)
  have hν2 : ν ≤ 1 / 2 := hνν.trans (min_le_right _ _)
  obtain ⟨CZ₁, hrf2⟩ := hrf1 ν hν hν1
  refine ⟨max CZ₁ 0, le_max_right _ _, fun CZ hCZ κc hρ hρ1 hcξ hCξ hCI => ?_⟩
  have hCZ0 : 0 ≤ CZ := (le_max_right _ _).trans hCZ
  obtain ⟨CJ, cJ, M₁, hCJ, hcJ, hrf3⟩ :=
    hrf2 CZ ((le_max_left _ _).trans hCZ) κc hρ hcξ hCξ hCI
  obtain ⟨Cu, hCu, hdec⟩ :=
    Config.bandData_decay c β hc hβ { κc with CJ := CJ, cJ := cJ } hρ hρ1 hcξ hCξ
  refine ⟨CJ, cJ, max M₁ 1, Cu, hCJ, hcJ, hCu, fun c₀ M hc₀ hM => ?_⟩
  have hM1 : 1 ≤ M := (le_max_right _ _).trans hM
  filter_upwards [hrf3 c₀ M hc₀ ((le_max_left _ _).trans hM),
    Config.bandData_basic c β ν c₀ CZ hc hβ hν hν2 hc₀ hCZ0,
    Config.bandData_analytic c β ν c₀ CZ hc hβ hν hν2 hc₀ hCZ0
      { κc with CJ := CJ, cJ := cJ } hρ hcξ hCξ M hM1,
    hdec ν c₀ CZ M hν hν2 hc₀ hCZ0 hM1] with g h4 h1 h2 h3
  intro ι _ cfg hb hh hsv n
  exact RealFormData.hyp_of_fields _ (h1 ι cfg hb hh M _ n) (h2 ι cfg hb hh hsv n)
    (h3 ι cfg hb hh hsv n) (h4 ι cfg hb hh hsv n)

/-- **Smallness of the band data** (lines 1576–1600, 1794): for any thresholds `g₀, Kc, Cs`,
`D.Small g₀ Kc Cs` for `g` small, once `M ≥ M₀` (`‖F‖ ≤ Cg^{−C}λ`, `M₀` independent of the
thresholds and of `c₀`): `K = g^{−.039} ≥ Kc(1 + log(1/d))`, `‖Q‖ ≤ Ce^{−cK}` by decay and
separation, and the terms of `J₀` other than `F` are `O(e^{−cK} g^{−C})` or `O(e^{−c'J})`
(`c_J > 0` makes `C_J e^{−c_J K} 𝒰ᵀ𝒰` small, `‖𝒰ᵀ𝒰‖ ≤ Cg^{−C}` by (cubes); `ρ ≤ 1` as in (fastF)
and (cubes)). -/
theorem Config.bandData_small : ∀ c β : ℝ, 0 < c → 0 < β → ∀ ν CZ : ℝ, 0 < ν → ν ≤ 1 / 2 →
    0 ≤ CZ → ∀ κc : BandConsts, 0 < κc.ρ → κc.ρ ≤ 1 → 0 < κc.cξ → 0 < κc.Cξ → 0 < κc.cJ →
    ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M →
    ∀ c₀ : ℝ, 0 < c₀ → ∀ g₀ Kc Cs : ℝ, 0 < g₀ → 0 < Cs → ∀ᶠ g in 𝓝[>] 0,
      ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g → cfg.Hyp g c β ν c₀ →
        cfg.SiteVecs g κc → ∀ n : ℤ, (cfg.bandData g c₀ CZ β M κc n).Small g₀ Kc Cs :=
  Config.bandData_small_of band_fastF band_cubes

/-! ### Compact configurations -/

/-- **The band data of a compact configuration satisfy `RealFormData.Hyp`** (line 1712:
`D' = 0`, no residual, `Z_κ = 0`, `θ = 0`, `α = 1`; the steps of `Reduction/BandForms.lean`
with `σ = D = R = 0`, the packing in place of the separation). -/
theorem CompactConfig.bandData_hyp : ∃ CI₀ : ℝ, 0 < CI₀ ∧
    ∀ β : ℝ, 0 < β → ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ →
    ∀ κc : BandConsts, 0 < κc.ρ → κc.ρ ≤ 1 → 0 < κc.cξ → 0 < κc.Cξ →
      CI₀ * (1 + κc.Cξ) ^ 2 ≤ κc.CI →
    ∃ CJ cJ M₁ Cu : ℝ, 0 < CJ ∧ 0 < cJ ∧ 0 < Cu ∧ ∀ M : ℝ, M₁ ≤ M →
      ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (cc : CompactConfig ι), cc.Hyp g β ν →
        cc.SiteVecs g κc → ∀ n : ℤ,
          (cc.bandData g M { κc with CJ := CJ, cJ := cJ } n).Hyp Cu :=
  CompactConfig.bandData_hyp_of_decay CompactConfig.bandData_decay

/-- **Smallness of the band data of a compact configuration** (line 1794). -/
theorem CompactConfig.bandData_small : ∀ β ν : ℝ, 0 < β → 0 < ν → ν ≤ 1 / 2 →
    ∀ κc : BandConsts, 0 < κc.ρ → κc.ρ ≤ 1 → 0 < κc.cξ → 0 < κc.Cξ → 0 < κc.cJ →
    ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M →
    ∀ g₀ Kc Cs : ℝ, 0 < g₀ → 0 < Cs → ∀ᶠ g in 𝓝[>] 0,
      ∀ (ι : Type) [Fintype ι] (cc : CompactConfig ι), cc.Hyp g β ν → cc.SiteVecs g κc →
        ∀ n : ℤ, (cc.bandData g M κc n).Small g₀ Kc Cs :=
  CompactConfig.bandData_small_of CompactConfig.band_fastF CompactConfig.band_cubes

end LTSmallExp.Comparison
