import LTSmallExp.Comparison.Reduction.BandGaps.GapGeom
import LTSmallExp.Comparison.Reduction.BandGaps.Geom
import LTSmallExp.Comparison.Reduction.BandGaps.UGram
import LTSmallExp.Comparison.Reduction.BandGaps.ResBand
import LTSmallExp.Comparison.Reduction.Nonfast
import LTSmallExp.Comparison.Fields.SiteHypConfig

/-!
# The gaps of the band form: the geometric facts of the bands of a configuration

For small `g` the band `n` of a configuration satisfies `GapGeom` at every real
`x ∈ [−11d/20, 11d/20]` (paper, lines 1438–1449 and 1491–1500): the site hypotheses
(`Config.siteHyp`) give `BandWell` for every site; the active marks satisfy `|z_i| ≤ 2d` and the
slow marks `z_j < −2d` by definition; the cores, tails and pieces are bounded as in `Geom` and
`UGram`; `ε_D = e^{−c''J}` by `innerMid_form`; and (res) holds with `ηR = g` by `res_band` with
`m = 1`.
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace LTSmallExp.Comparison.BandGaps

open LTFixedRank (L2 H1 toL2)
open GapGeomAux

namespace GapGeomConfig

open Classical in
/-- **The bands of a configuration satisfy `GapGeom`** for small `g`, with `ε_D = e^{−c''J}` and
`ηR = g`. -/
theorem gapGeom_eventually : ∀ c : ℝ, 0 < c → ∃ c'' : ℝ, 0 < c'' ∧
    ∀ β ν c₀ CZ : ℝ, 0 < β → ν ≤ 1 / 2 → 0 < c₀ → 0 < CZ → ∀ κc : BandConsts,
    ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g →
      cfg.Hyp g c β ν c₀ → cfg.SiteVecs g κc → ∀ (n : ℤ) (x : ℝ),
        x ∈ Set.Icc (-(11 / 20 * Scales.d₀' g)) (11 / 20 * Scales.d₀' g) →
        GapGeom (cfg.bandSites g c₀ CZ β n) κc ν β x (Real.exp (-(c'' * Scales.J g))) g := by
  intro c hc
  obtain ⟨c'', hc'', hform⟩ := innerMid_form c hc
  refine ⟨c'', hc'', fun β ν c₀ CZ hβ hν hc₀ hCZ κc => ?_⟩
  filter_upwards [Config.siteHyp c β ν c₀ hc, hform β ν c₀,
    ResBand.res_band c β ν c₀ CZ hc hβ hν hc₀ hCZ 1,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 20 by norm_num),
    eventually_d₀'_le (show (0 : ℝ) < 1 / 100 by norm_num),
    Scales.tendsto_K.eventually_ge_atTop 2,
    eventually_exp_neg_J_le hc (show (0 : ℝ) < 1 / 10 by norm_num),
    eventually_exp_neg_J_le hc'' (show (0 : ℝ) < 1 / 8 by norm_num)]
    with g hsite hmid hres hg hd hK hpc hεD
  intro ι _ cfg hb hh hsv n x hx
  obtain ⟨hg0, hg1⟩ := hg
  have hκ : 0 < bandMom g n := Real.exp_pos _
  have hd0 : 0 < Scales.d₀' g := Real.rpow_pos_of_pos hg0 _
  have hwell : ∀ i, BandWell g ν β (cfg.t i) (bandMom g n) (cfg.x i) (cfg.C g i)
      (cfg.tail g i) := fun i =>
    { hyp := hsite ι cfg hb hh i
      hν := hν
      hg := hg0
      hκ := hκ
      bdd := by
        obtain ⟨B, hB⟩ := hb.V_bdd
        exact ⟨B, fun y => (cfg.Y_le_V g hb.V_nonneg i y).trans (hB (Set.mem_range_self _))⟩ }
  have hvec : (cfg.bandSites g c₀ CZ β n).VecHyp κc :=
    { κ_pos := hκ
      t_pos := hb.t_pos
      pole_ne := fun i => (hwell i).pole_pos.ne'
      vecs := hsv }
  exact
    { vec := hvec
      disj := Finset.disjoint_left.2 fun i hia his => by
        have h1 : |cfg.mark g (bandMom g n) i| ≤ 2 * Scales.d₀' g := (cfg.mem_active).1 hia
        have h2 : cfg.mark g (bandMom g n) i < -(2 * Scales.d₀' g) := (Finset.mem_filter.1 his).2
        linarith [neg_abs_le (cfg.mark g (bandMom g n) i)]
      wellA := fun i _ => hwell i
      wellS := fun j _ => hwell j
      pl_eq := fun i _ => rfl
      markA := fun i hi => (cfg.mem_active).1 hi
      markS := fun j hj => le_of_lt (Finset.mem_filter.1 hj).2
      x_mem := hx
      q_meas := measurable_qb cfg hb n
      q_nonneg := qb_nonneg cfg hg0.le n
      q_bdd := qb_bdd cfg hb n
      θ_meas := measurable_extθ cfg hb n
      θ_nonneg := extθ_nonneg cfg n
      θ_bdd := extθ_bdd cfg hg0 (by linarith) hb hh n
      Z_meas := measurable_extZ cfg n
      Z_nonneg := extZ_nonneg cfg hCZ.le n
      Z_bdd := extZ_bdd cfg n
      R_eq := rfl
      R_meas := measurable_resPiece cfg hb n
      R_nonneg := resPiece_nonneg cfg hb n
      R_bdd := resPiece_bdd cfg hb n
      M_meas := Geom.measurable_midPiece cfg hb n
      M_nonneg := Geom.midPiece_nonneg cfg n
      M_bdd := Geom.midPiece_bdd cfg hb n
      innerW_nonneg := fun i _ => by
        show 0 ≤ cfg.innerWeight g β n i
        unfold Config.innerWeight
        exact integral_nonneg fun y => mul_nonneg
          (Finset.sum_nonneg fun j _ => cfg.D_nonneg g j y)
          (add_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
            (mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)))
      α_sq := Or.inl (ext_α_sq cfg n)
      C_meas := Geom.measurable_bs_C cfg hb n
      C_nonneg := Geom.bs_C_nonneg cfg n
      C_bdd := Geom.bs_C_bdd cfg hb n
      C_int := Geom.integrable_bs_C cfg hb n
      σ_meas := Geom.measurable_bs_σ cfg hb n
      σ_nonneg := Geom.bs_σ_nonneg cfg hb n
      σ_bdd := Geom.bs_σ_bdd cfg hb n
      core_sep := Geom.core_sep cfg hg0 hb hh hβ.le hpc hd hK n
      core_mass := fun a _ => Geom.core_mass_le cfg hg0 hg1.le hb hh hν n a
      tail_sum := Geom.tail_sum_le cfg hg0 hb hh hpc hd n
      εD_nonneg := (Real.exp_pos _).le
      εD_le := hεD
      form_mid := fun w => by
        have h : (cfg.bandSites g c₀ CZ β n).midPiece = cfg.innerMidBand g n := by
          rw [Geom.midPiece_eq]
          funext y
          simp only [Config.bandScale, Config.innerMidBand, LTFixedRank.rescale, zero_add,
            inv_pow]
        rw [h]
        exact (hmid ι cfg hb hh n w).2
      res := fun fR => by
        have hxd : |x| ≤ Scales.d₀' g := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have h := hres ι cfg hb hh n x hxd fR
        rw [pow_one, ← Geom.midPiece_eq cfg (c₀ := c₀) (CZ := CZ) (β := β) n] at h
        exact h }

end GapGeomConfig

end LTSmallExp.Comparison.BandGaps
