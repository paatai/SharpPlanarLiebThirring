import LTSmallExp.Comparison.Cubes.BqData
import LTSmallExp.Comparison.Cubes.Densities
import LTSmallExp.Comparison.Reduction.BandOffsumPairHyp

/-!
# The band data of (cubes) for `c ↦ B_q U`: configurations

(paper, lines 1376–1416.) For small `g`, the bands of a configuration with `Basic`, `Hyp` and site
vectors have the band data `BandSites.BqData κc C`, with `C` depending only on `c`, `β` and `κc`.

Sources: `Config.bandSites_vecHyp` (site vectors), `Config.bandSites_siteFieldBounds` (field bounds,
`1 ≤ C`), the poles `k₁(C_i + σ_i) > 0` of the active sites (`BandGaps.BandWell.pole_pos` of the
wells of the gap geometry, `GapGeom.wellA`) and the marks `|log(p_i/κ)| ≤ 2d` of the active sites
with `S.Y i = C_i + σ_i` and `k₁(Ŷ_i) = κ⁻¹ k₁(Y_i)` (`BandSites.pole_bs`); the separation from (i)
`K/t_j ≤ |x_i − x_j|` for `t_i ≤ t_j` (`Hyp.sep_center`) and `t_j ≤ 2κ` for active `j`
(`BandGaps.Geom.t_le_two_mul`), so `|x̂_i − x̂_j| = κ|x_i − x_j| ≥ K/2`; the bounds of `q` as in the
gap geometry (`BandGaps.GapGeom`: `q_meas`, `q_nonneg`, `q_bdd`); the bounds of `q_F` from those of
the cores (`C_meas`, `C_nonneg`, `C_bdd`, `C_int` there, read in physical units, and
`dens C_j = C_j/∫C_j`); and `q ≤ q̂_F` from `fast \ omitted ⊆ fast`, `g ≥ 0` and `dens C_j ≥ 0`.
-/

open Filter Topology

noncomputable section

namespace LTSmallExp.Comparison

/-- **The band data of (cubes) for `c ↦ B_q U`, configurations.** -/
theorem Config.bandSites_bqData : ∀ c β : ℝ, 0 < c → 0 < β → ∀ κc : BandConsts,
    0 < κc.ρ → κc.ρ ≤ 1 → 0 < κc.cξ → 0 < κc.Cξ → ∃ C : ℝ, 1 ≤ C ∧
    ∀ ν c₀ CZ : ℝ, 0 < ν → ν ≤ 1 / 2 → 0 < c₀ → 0 ≤ CZ →
    ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g →
      cfg.Hyp g c β ν c₀ → cfg.SiteVecs g κc → ∀ n : ℤ,
        (cfg.bandSites g c₀ CZ β n).BqData κc C := by
  intro c β hc hβ κc hρ hρ1 hcξ hCξ
  obtain ⟨C, hC1, hF⟩ := Config.bandSites_siteFieldBounds c β hc hβ κc hρ hρ1 hcξ hCξ
  refine ⟨C, hC1, fun ν c₀ CZ hν hν2 hc₀ hCZ => ?_⟩
  filter_upwards [hF ν c₀ CZ hν hν2,
    Config.eventually_bandSites_pairHyp c β ν c₀ CZ hc hβ hν hν2 hc₀ hCZ κc,
    BandSiteFacts.eventually_d₀'_le (show (0 : ℝ) < 1 / 25 by norm_num),
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with g hFg hPg hdg hg
  intro ι _ cfg hb hh hsv n
  classical
  have hp := hPg ι cfg hb hh hsv n
  obtain ⟨BV, hBV⟩ := hb.V_bdd
  have hCB : ∀ j y, cfg.C g j y ≤ BV := fun j y =>
    (le_add_of_nonneg_right (cfg.tail_nonneg g hb.V_nonneg j y)).trans
      ((cfg.Y_le_V g hb.V_nonneg j y).trans (hBV (Set.mem_range_self y)))
  have hd0 : ∀ j y, 0 ≤ dens (cfg.C g j) y := fun j y =>
    div_nonneg (cfg.C_nonneg g j y) (MeasureTheory.integral_nonneg (cfg.C_nonneg g j))
  -- the fast weight of a set of sites, in physical units
  have hW : ∀ s : Finset ι, Measurable (fastWeight g (cfg.C g) s) ∧
      (∀ y, 0 ≤ fastWeight g (cfg.C g) s y) ∧
      (∀ y, fastWeight g (cfg.C g) s y ≤ g * ∑ j ∈ s, BV / mass (cfg.C g j)) ∧
      MeasureTheory.Integrable (fastWeight g (cfg.C g) s) := fun s =>
    ⟨measurable_const.mul (Finset.measurable_sum _ fun j _ =>
        (cfg.measurable_C g hb j).div_const _),
      fun y => mul_nonneg hg.1.le (Finset.sum_nonneg fun j _ => hd0 j y),
      fun y => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
        div_le_div_of_nonneg_right (hCB j y)
          (MeasureTheory.integral_nonneg (cfg.C_nonneg g j))) hg.1.le,
      (MeasureTheory.integrable_finsetSum _ fun j _ =>
        (cfg.integrable_C hb j).div_const _).const_mul _⟩
  -- a weight in band units
  have hbs : ∀ {W : Plane → ℝ}, Measurable W → (∀ y, 0 ≤ W y) → ∀ {M : ℝ}, (∀ y, W y ≤ M) →
      Measurable ((cfg.bandSites g c₀ CZ β n).bs W) ∧
        (∀ y, 0 ≤ (cfg.bandSites g c₀ CZ β n).bs W y) ∧
        BddAbove (Set.range ((cfg.bandSites g c₀ CZ β n).bs W)) := by
    intro W hWm hW0 M hWM
    refine ⟨measurable_const.mul (hWm.comp (measurable_const_smul _)),
      fun y => mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (hW0 _),
      ⟨((cfg.bandSites g c₀ CZ β n).κ ^ 2)⁻¹ * M, ?_⟩⟩
    rintro _ ⟨y, rfl⟩
    exact mul_le_mul_of_nonneg_left (hWM _) (inv_nonneg.2 (sq_nonneg _))
  have hq := hW ((cfg.bandSites g c₀ CZ β n).fast \ (cfg.bandSites g c₀ CZ β n).omitted)
  have hqb := hbs hq.1 hq.2.1 hq.2.2.1
  have hF' := hW (cfg.bandSites g c₀ CZ β n).fast
  exact
    { vec := hp.vec
      g_pos := hg.1
      g_le := hg.2.le
      d_le := hdg
      fields := fun i hi => hFg ι cfg hb hh n hp.vec i hi
      pole_pos := fun i _ => by
        rw [(cfg.bandSites g c₀ CZ β n).pole_bs hp.vec.κ_pos]
        exact mul_pos (inv_pos.2 hp.vec.κ_pos) ((pole_nonneg _).lt_of_ne' (hp.vec.pole_ne i))
      mark := fun i hi => by
        rw [(cfg.bandSites g c₀ CZ β n).pole_bs hp.vec.κ_pos, inv_mul_eq_div, ← hp.pl_eq i]
        exact hp.mark i hi
      sep := Cubes.sep_of_pairHyp hp hg.1 (hg.2.trans (by norm_num))
      qb_meas := hqb.1
      qb_nonneg := hqb.2.1
      qb_bdd := hqb.2.2
      qF_meas := hF'.1
      qF_nonneg := hF'.2.1
      qF_bdd := ⟨_, Set.forall_mem_range.2 hF'.2.2.1⟩
      qF_int := hF'.2.2.2
      qb_le := fun y => by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (sq_nonneg _))
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          Finset.sdiff_subset fun j _ _ => hd0 j _) hg.1.le }

end LTSmallExp.Comparison
