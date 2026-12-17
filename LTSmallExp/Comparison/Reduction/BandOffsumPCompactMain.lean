import LTSmallExp.Comparison.Reduction.BandOffsumPCompactHyp
import LTSmallExp.Comparison.Reduction.BandOffsumPCompactSum

/-!
# Section 10: (offsum), the slow receivers of a compact configuration

(Paper, lines 1737–1775, 1712.) In every band the band term of `PᵀP` is at most `3H_n`
(`BandSites.SlowBandHyp.offP_le`, with the hypotheses of `CompactConfig.slowBandHyp`), the
receiving weights obey the pair claim (`OffsumP.eventually_recvWeight_le`, with the hypotheses of
`CompactConfig.eventually_pairHyp`), and the sum over the bands (`CompactConfig.bandSum_le`) gives
`30 · 4π² C'² e^{−dA/16} G ≤ e^{−dK/32} G`.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank.Exps (r)

namespace CompactConfig

variable {ι : Type*} [Fintype ι] (cc : CompactConfig ι) {g : ℝ}

theorem offG_nonneg {κc : BandConsts} (ht : ∀ i, 0 < cc.t i) (he : ∀ i, 0 ≤ cc.eSelf g κc i) :
    0 ≤ cc.offG g κc := by
  unfold offG
  refine add_nonneg (Finset.sum_nonneg fun i _ =>
    mul_nonneg (Real.rpow_nonneg (ht i).le _) (he i)) (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_))
  split_ifs
  · exact mul_nonneg (Real.rpow_nonneg (le_min (ht i).le (ht j).le) _) (sq_nonneg _)
  · exact le_rfl

end CompactConfig

/-- **(offsum), the slow receivers, compact case** (lines 1737–1775, 1712): the formula of
`CompactOffsumPStatement`, with `c' = 1/32`. -/
theorem CompactConfig.offsumP_aux : ∀ β : ℝ, 0 < β → ∀ κc : BandConsts, 0 < κc.ρ → κc.ρ ≤ 1 →
    0 < κc.cξ → 0 < κc.Cξ → ∃ c' : ℝ, 0 < c' ∧ ∀ ν : ℝ, 0 < ν → ν ≤ 1 / 2 →
    ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (cc : CompactConfig ι), cc.Hyp g β ν →
      cc.SiteVecs g κc →
        ∑' n : ℤ, ENNReal.ofReal (Real.exp (r g * (Scales.d₀' g * n))) *
            ((⨆ z ∈ bandRect (Scales.d₀' g),
                ENNReal.ofReal (schattenPow (3 / 2) ((cc.bandSites g n).PtP κc z))) +
              ∑ k ∈ Finset.univ.filter fun k =>
                  |(cc.bandSites g n).zmk k| ≤ 11 / 20 * Scales.d₀' g,
                ENNReal.ofReal ‖(cc.bandSites g n).PtP κc ((cc.bandSites g n).zmk k) k k‖) ≤
          ENNReal.ofReal (Real.exp (-(c' * Scales.d₀' g * Scales.K g)) * cc.offG g κc) := by
  intro β hβ κc hρ hρ1 hcξ hCξ
  obtain ⟨C', hC', hfar⟩ := eventually_farFieldBounds hρ hρ1 hβ hcξ hCξ
  obtain ⟨cw, M, hcw, -, hpair⟩ := CompactConfig.eventually_pairHyp β hβ κc hρ hρ1 hcξ hCξ
  refine ⟨1 / 32, by norm_num, fun ν hν hν2 => ?_⟩
  filter_upwards [self_mem_nhdsWithin, hfar ν hν hν2, hpair ν hν hν2,
    OffsumP.eventually_recvWeight_le hcw, OffsumP.eventually_compactSmall hρ C'] with
    g hg hF hpg hrecv hs
  intro ι _ cc hh hsv
  have hg : 0 < g := hg
  obtain ⟨hcore, hP⟩ := hpg ι cc hh hsv
  have hB := cc.bandSum_le hh hg hcore hP (hrecv ι cc.t cc.x cc.C (cc.eSelf g κc) hP)
    hs.d_pos hs.r_le (fun n => (⨆ z ∈ bandRect (Scales.d₀' g),
        ENNReal.ofReal (schattenPow (3 / 2) ((cc.bandSites g n).PtP κc z))) +
      ∑ k ∈ Finset.univ.filter fun k => |(cc.bandSites g n).zmk k| ≤ 11 / 20 * Scales.d₀' g,
        ENNReal.ofReal ‖(cc.bandSites g n).PtP κc ((cc.bandSites g n).zmk k) k k‖)
    fun n => (cc.slowBandHyp hh hsv hg hν2 hcore hC'.le hF hs.d_pos.le hs.d_le hs.d_lt hs.A_ge
      hs.E_le n).offP_le
  refine hB.trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_right hs.absorb (cc.offG_nonneg hP.t_pos hP.e_nonneg)

end LTSmallExp.Comparison
