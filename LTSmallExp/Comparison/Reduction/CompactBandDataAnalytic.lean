import LTSmallExp.Comparison.Reduction.BandDataAnalyticMain
import LTSmallExp.Comparison.Reduction.CompactCoupling
import LTSmallExp.Comparison.Reduction.OffsumActive

/-!
# Section 9: the analytic fields of the band data of a compact configuration

(paper, lines 1560–1563, 1585, 1712.) The active sites of the band `κ` of a compact configuration
have `|log(t_i/κ)| ≤ 2d` with `p_i = t_i`, so the shifted band rectangle lies in the site disk of
the native well (`shift_mem_siteDisk`), and the band-unit densities are square integrable since
`0 ≤ C_i ≤ V` is bounded (`CompactConfig.memLp_C_of_bddAbove`). Hence every band satisfies
`BandSites.AnalyticHyp`, and `BandSites.AnalyticHyp.analyticFields` gives the analytic fields of
`CompactConfig.bandData`.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace LTSmallExp.Comparison

/-- **The analytic fields of the band data of a compact configuration** (lines 1560–1563, 1585,
1712): `Q`, `J₀` and the sources `s_i^λ` are holomorphic on the band rectangle, complex symmetric,
real on the real axis, and `Q_ii = 0`. -/
theorem CompactConfig.bandData_analytic : ∀ β ν : ℝ, 0 < β → 0 < ν → ν ≤ 1 / 2 →
    ∀ κc : BandConsts, 0 < κc.ρ → 0 < κc.cξ → 0 < κc.Cξ → ∀ M : ℝ, ∀ᶠ g in 𝓝[>] 0,
      ∀ (ι : Type) [Fintype ι] (cc : CompactConfig ι), cc.Hyp g β ν → cc.SiteVecs g κc →
        ∀ n : ℤ, (cc.bandData g M κc n).AnalyticFields := by
  intro β ν _ _ hν2 κc hρ _ hCξ M
  filter_upwards [BandSiteFacts.eventually_d₀'_le (show 0 < min (κc.ρ / 4) 1 by positivity),
    self_mem_nhdsWithin] with g hd hg
  intro ι _ cc hh hsv n
  have hg : 0 < g := hg
  set S := cc.bandSites g n
  have hd1 : Scales.d₀' g ≤ 1 := hd.trans (min_le_right _ _)
  have hdr : 4 * Scales.d₀' g ≤ κc.ρ := by linarith [hd.trans (min_le_left (κc.ρ / 4) 1)]
  have hdens : ∀ i ∈ S.active, MemLp (dens (S.bs (S.Y i))) 2 volume := fun i _ =>
    cc.memLp_dens_bs hh (cc.memLp_C_of_bddAbove hg hν2 hh hh.V_bdd) n i
  have hpole : ∀ i, pole (S.C i + S.σ i) = cc.t i := fun i => (cc.bandSites_pl n i).symm
  have hdisk : ∀ i ∈ S.active, ∀ z ∈ bandRect (Scales.d₀' S.g),
      z + (Real.log (S.κ / S.t i) : ℂ) ∈
        siteDisk (nativeWell (S.t i) (S.x i) (S.C i) (S.σ i)) κc.ρ := by
    intro i hi z hz
    have hmark : |Real.log (pole (S.C i + S.σ i) / S.κ)| ≤ 2 * Scales.d₀' g := by
      rw [hpole]
      exact cc.bandSites_active n hi
    exact shift_mem_siteDisk (hh.t_pos i) (Real.exp_pos _) (by rw [hpole]; exact hh.t_pos i)
      hmark hdr hz
  have hsite := fun i => (cc.siteHyp hh i).rescale_origin (Real.exp_pos (Scales.d₀' g * n))
  refine BandSites.AnalyticHyp.analyticFields (S := S) (κc := κc)
    { d_le := hd1
      src_holo := fun i hi =>
        S.differentiableOn_actSrc κc i (hsv i) (hdens i hi) (isOpen_bandRect _) (hdisk i hi)
      src_conj := fun i hi z hz => S.actSrc_conj κc i (hsv i) (hdisk i hi z hz)
      src_bound := ⟨κc.Cξ * ∑ j ∈ S.active, (eLpNorm (dens (S.bs (S.Y j))) 2 volume).toReal,
        fun i hi z hz => (S.norm_actSrc_le κc i (hsv i) (hdens i hi) (hdisk i hi z hz)).trans
          (mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun j => (eLpNorm (dens (S.bs (S.Y j))) 2 volume).toReal)
              (fun j _ => ENNReal.toReal_nonneg) hi) hCξ.le)⟩
      dens_meas := fun i _ => by
        rw [S.bs_Y_eq i]
        exact ((hsite i).core_meas.add (hsite i).tail_meas).div_const _
      dens_nonneg := fun i _ y => by
        rw [S.bs_Y_eq i]
        exact OneSiteFields.dens_nonneg (hsite i) hν2 hg y
      dens_memLp := hdens } (g ^ M)

end LTSmallExp.Comparison
