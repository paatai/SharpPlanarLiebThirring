import LTSmallExp.Comparison.Reduction.OffsumPCDefs
import LTSmallExp.Comparison.Reduction.BandDataHypDefs
import LTSmallExp.Comparison.TraceExp.AssemblyPole

/-!
# Section 10: (offsum), the slow receivers of a configuration: the hypotheses on the sites

(paper, lines 1361–1373, 1737–1775.) The configuration twin of `CompactConfig.eventually_pairHyp`:
for small `g` the sites of a configuration with (i)–(iii) and site vectors satisfy
`OffsumPC.RecvHyp` with the poles `p_i`, the nominal momenta `t_i`, the centers `x_i` and the
energies `e_i = Config.eSelf` of the pole fields, and the cores have the core bounds with the
poles.

## Proof
* The core bounds: `Config.eventually_coreBounds`; `p_i > 0` is `CoreBounds.pos`, `t_i > 0` is
  `Config.Basic.t_pos`.
* `|log(p_i/t_i)| ≤ e^{−cJ} ≤ 1/10`: `Config.Hyp.pole_close` and `J → ∞`.
* `e_i ≥ 0`: `e_i = respEnergy p_i q u` with `q ≥ 0` (`respEnergy_nonneg`, `fastWeight_nonneg`).
* The separation of the centers: `Config.Hyp.sep_center`.
* The witness: `Config.gain_witness` with the constants `c₁, C₁` of `sitePoleField_bounds` and
  `R₀ = 20`, at the receiver `j` (the slower site) with the field `u = Config.poleField g κc j`.
  This field has the pole field bounds by `sitePoleField_bounds`, with `Config.siteHyp` and the
  site vector `cfg.SiteVecs g κc j`, since `pole (C_j + σ_j) = pole Y_j = p_j`.
-/

open MeasureTheory Set Metric Filter Topology

noncomputable section

namespace LTSmallExp.Comparison

/-- **The hypotheses on the sites at the receivers** (lines 1361–1373): for small `g` the
cores of a configuration have the core bounds with the poles, and the sites satisfy
`OffsumPC.RecvHyp` with the energies `e_i = Config.eSelf` and a witness constant `cw`. -/
theorem Config.eventually_recvHyp : ∀ c β : ℝ, 0 < c → 0 < β → ∀ κc : BandConsts, 0 < κc.ρ →
    κc.ρ ≤ 1 → 0 < κc.cξ → 0 < κc.Cξ → ∃ cw M : ℝ, 0 < cw ∧ 0 < M ∧
    ∀ ν c₀ : ℝ, 0 < ν → ν ≤ 1 / 2 → ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (cfg : Config ι),
      cfg.Basic g → cfg.Hyp g c β ν c₀ → cfg.SiteVecs g κc →
        (∀ j, CoreBounds g M (cfg.pl g j) (cfg.x j) (cfg.C g j)) ∧
          OffsumPC.RecvHyp g cw (cfg.pl g) cfg.t cfg.x (cfg.eSelf g κc) := by
  intro c β hc hβ κc hρ hρ1 hcξ hCξ
  obtain ⟨M, hM, hcore⟩ := Config.eventually_coreBounds
  obtain ⟨c₁, C₁, hc₁, -, hpole⟩ := sitePoleField_bounds κc.ρ hρ hρ1 β κc.cξ κc.Cξ hβ hcξ hCξ
  obtain ⟨cw, hcw, hgain⟩ := Config.gain_witness c₁ C₁ 20 hc₁
  refine ⟨cw, M, hcw, hM, fun ν c₀ hν hν2 => ?_⟩
  have hJ : ∀ᶠ g in 𝓝[>] 0, Real.exp (-(c * Scales.J g)) ≤ 1 / 10 := by
    filter_upwards [Scales.tendsto_J.eventually_ge_atTop (Real.log 10 / c)] with g hg
    have h1 : Real.log 10 ≤ c * Scales.J g := by
      rw [div_le_iff₀ hc] at hg
      linarith
    calc Real.exp (-(c * Scales.J g)) ≤ Real.exp (-Real.log 10) :=
          Real.exp_le_exp.2 (by linarith)
      _ = 1 / 10 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  filter_upwards [hcore c β ν c₀ hc hβ hν hν2, hpole ν hν hν2, hgain c β ν c₀ hc hβ hν hν2,
    Config.siteHyp c β ν c₀ hc, hJ, self_mem_nhdsWithin] with g hcg hpg hgg hsite hJg hg
  intro ι _ cfg hb hh hsv
  have hcb := hcg ι cfg hb hh
  have hq0 : ∀ (s : Finset ι) (y : Plane), 0 ≤ fastWeight g (cfg.C g) s y := fun s y =>
    mul_nonneg (le_of_lt hg) (Finset.sum_nonneg fun j _ =>
      div_nonneg (cfg.C_nonneg g j y) (integral_nonneg (cfg.C_nonneg g j)))
  refine ⟨hcb, ?_⟩
  exact
    { p_pos := fun i => (hcb i).pos
      t_pos := hb.t_pos
      pole_close := fun i => (hh.pole_close i).trans hJg
      e_nonneg := fun i => respEnergy_nonneg (hq0 _) _
      sep := hh.sep_center
      witness := fun i j hij => hgg ι cfg hb hh j i hij (cfg.poleField g κc j)
        (hpg _ _ _ _ (hsite ι cfg hb hh j) (hsv j)) }

end LTSmallExp.Comparison
