import LTSmallExp.Comparison.Reduction.BandCoupling
import LTSmallExp.Comparison.Reduction.BandDataHypDefs
import LTSmallExp.Comparison.Fields.SiteVecUniform
import LTFixedRank.Shallow.Budget.Scale

/-!
# Section 9: the coupling of a pair of active sites, compact case

(paper, lines 1712, 1716–1725, 1866–1870.) A compact configuration has no tails (`σ = 0`) and its
nominal momenta are the poles, `p_i = t_i`. The band-level statements of
`Reduction/BandCoupling.lean` apply once the band-unit densities are square integrable, which
holds for square integrable templates. The separation of a pair of comparable poles comes from the
packing of the supports (`CompactConfig.Hyp.pack`) and the centers in the supports.

* `BandSites.memLp_dens_bs`: band-unit densities of square integrable wells.
* `CompactConfig.physVec`, `CompactConfig.Qsym`: the physical site vectors and the coupling.
* `CompactConfig.Qm_eq_Qsym`: `Q_kl(x) = Q_ij(dn + x)` for active `k ≠ l` of the band `n`.
* `CompactConfig.one_le_min_t_mul_dist`: `min(t_i, t_j)|x_i − x_j| ≥ 1` when `s_ij ≤ 4d`.
* `CompactConfig.Qsym_asymp`, `CompactConfig.band_coupling_of_memLp`: the coupling of the compact
  case for square integrable templates.
* `CompactConfig.memLp_C_of_bddAbove`, `CompactConfig.band_coupling_of_bddAbove`: bounded
  potentials have square integrable templates, and the coupling for bounded potentials.
* `CompactConfig.band_coupling_main`: `CompactCouplingStatement`.
-/

open MeasureTheory Set Metric Filter Topology

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (rescale besselK0 besselK1)

namespace BandSites

variable {ι : Type*} (S : BandSites ι)

/-- Band-unit densities of square integrable wells are square integrable. -/
theorem memLp_dens_bs (hκ : 0 < S.κ) {W : Plane → ℝ} (hW : MemLp W 2) (hWm : Measurable W) :
    MemLp (dens (S.bs W)) 2 := by
  have e : dens (S.bs W) = fun y => (mass (S.bs W))⁻¹ * S.bs W y := by
    funext y
    rw [dens, div_eq_inv_mul]
  rw [e, S.bs_eq_rescale]
  exact (LTFixedRank.Budget.memLp_rescale hW hWm hκ).const_mul _

end BandSites

namespace CompactConfig

variable {ι : Type*} [Fintype ι] (cc : CompactConfig ι) {g : ℝ}

theorem bandSites_Y (n : ℤ) (i : ι) : (cc.bandSites g n).Y i = cc.C i := by
  show cc.C i + (0 : ι → Plane → ℝ) i = cc.C i
  rw [Pi.zero_apply, add_zero]

theorem bandSites_pl (n : ℤ) (i : ι) :
    (cc.bandSites g n).pl i = pole ((cc.bandSites g n).Y i) := by
  rw [cc.bandSites_Y]
  rfl

theorem bandSites_vecHyp {β ν : ℝ} {κc : BandConsts} (h : cc.Hyp g β ν)
    (hsv : cc.SiteVecs g κc) (n : ℤ) : (cc.bandSites g n).VecHyp κc :=
  ⟨Real.exp_pos _, h.t_pos, fun i => by rw [← cc.bandSites_pl]; exact (h.t_pos i).ne', hsv⟩

/-- The site vector of the site `i` in physical units, the same in every band. -/
def physVec {β ν : ℝ} {κc : BandConsts} (h : cc.Hyp g β ν) (hsv : cc.SiteVecs g κc) (i : ι) :
    SiteVector g (cc.C i + 0) κc.ρ κc.cξ κc.Cξ :=
  (hsv i).some.move (h.t_pos i) (cc.x i) (BandSites.nativeWell_eq _ _ _ _)
    (by rw [add_zero]; exact (h.t_pos i).ne')

theorem bandSites_physVec {β ν : ℝ} {κc : BandConsts} (h : cc.Hyp g β ν)
    (hsv : cc.SiteVecs g κc) (n : ℤ) (i : ι) :
    (cc.bandSites g n).physVec (cc.bandSites_vecHyp h hsv n) i = cc.physVec h hsv i := rfl

/-- The coupling `Q_ij` of a compact configuration, the same in every band. -/
def Qsym {β ν : ℝ} {κc : BandConsts} (h : cc.Hyp g β ν) (hsv : cc.SiteVecs g κc) (i j : ι)
    (y : ℝ) : ℝ :=
  (pairEntryRe (cc.physVec h hsv i) (cc.physVec h hsv j) y +
    pairEntryRe (cc.physVec h hsv j) (cc.physVec h hsv i) y) / 2

/-- The derivative `Q_ij'` of the coupling. -/
def Qsym' {β ν : ℝ} {κc : BandConsts} (h : cc.Hyp g β ν) (hsv : cc.SiteVecs g κc) (i j : ι)
    (y : ℝ) : ℝ :=
  (deriv (pairEntryRe (cc.physVec h hsv i) (cc.physVec h hsv j)) y +
    deriv (pairEntryRe (cc.physVec h hsv j) (cc.physVec h hsv i)) y) / 2

theorem Qsym_comm {β ν : ℝ} {κc : BandConsts} (h : cc.Hyp g β ν) (hsv : cc.SiteVecs g κc)
    (i j : ι) (y : ℝ) : cc.Qsym h hsv i j y = cc.Qsym h hsv j i y := by
  rw [Qsym, Qsym, add_comm]

theorem bandSites_active (n : ℤ) {i : ι} (hi : i ∈ (cc.bandSites g n).active) :
    |Real.log ((cc.bandSites g n).pl i / (cc.bandSites g n).κ)| ≤
      2 * Scales.d₀' (cc.bandSites g n).g := by
  classical
  change i ∈ cc.active g (bandMom g n) at hi
  rw [CompactConfig.active, Finset.mem_filter] at hi
  exact hi.2

theorem memLp_dens_bs {β ν : ℝ} (h : cc.Hyp g β ν) (hL2 : ∀ i, MemLp (cc.C i) 2) (n : ℤ)
    (i : ι) : MemLp (dens ((cc.bandSites g n).bs ((cc.bandSites g n).Y i))) 2 := by
  rw [cc.bandSites_Y]
  exact (cc.bandSites g n).memLp_dens_bs (Real.exp_pos _) (hL2 i) (cc.siteHyp h i).core_meas

/-- **The band entries of a compact configuration** (lines 1241, 1450, 1712, 1724): for active
`k ≠ l` of the band `n` and `|x| < 0.7 d`, `Q_kl(x) = Q_ij(dn + x)`. -/
theorem Qm_eq_Qsym {β ν : ℝ} {κc : BandConsts} (h : cc.Hyp g β ν) (hsv : cc.SiteVecs g κc)
    (hL2 : ∀ i, MemLp (cc.C i) 2) (hρ : 27 / 10 * Scales.d₀' g ≤ κc.ρ) (n : ℤ)
    {k l : Fin (cc.bandSites g n).nAct} (hkl : k ≠ l) {x : ℝ}
    (hx : |x| < 7 / 10 * Scales.d₀' g) :
    (cc.bandSites g n).Qm κc x k l =
      (cc.Qsym h hsv ((cc.bandSites g n).site k) ((cc.bandSites g n).site l)
        (Scales.d₀' g * n + x) : ℂ) := by
  have hv := cc.bandSites_vecHyp h hsv n
  have hκ : Real.log (cc.bandSites g n).κ = Scales.d₀' g * n := Real.log_exp _
  rw [(cc.bandSites g n).Qm_eq_Qsym_of_active hv (cc.bandSites_pl n)
    (fun _ hi => cc.bandSites_active n hi) hρ (cc.memLp_dens_bs h hL2 n) hkl hx, hκ]
  rfl

/-- **Separation of a pair of comparable poles, compact case**: `min(t_i, t_j)|x_i − x_j| ≥ 1`
when `s_ij ≤ 4d` and `A ≥ 2e^{4d}`, from the packing of the supports and the centers in the
supports. -/
theorem one_le_min_t_mul_dist {β ν : ℝ} (h : cc.Hyp g β ν)
    (hA : 2 * Real.exp (4 * Scales.d₀' g) ≤ Scales.A g) {i j : ι} (hij : i ≠ j)
    (hs : sgap cc.t i j ≤ 4 * Scales.d₀' g) :
    1 ≤ min (cc.t i) (cc.t j) * dist (cc.x i) (cc.x j) := by
  have hti := h.t_pos i
  have htj := h.t_pos j
  have hcl : Scales.A g / 2 ≤ max (cc.t i) (cc.t j) * dist (cc.x i) (cc.x j) := by
    have hclosed : IsClosed {p : Plane × Plane |
        Scales.A g / 2 ≤ max (cc.t i) (cc.t j) * dist p.1 p.2} :=
      isClosed_le continuous_const (continuous_const.mul (continuous_fst.dist continuous_snd))
    have hsub : Function.support (cc.C i) ×ˢ Function.support (cc.C j) ⊆
        {p : Plane × Plane | Scales.A g / 2 ≤ max (cc.t i) (cc.t j) * dist p.1 p.2} := by
      rintro ⟨y, y'⟩ ⟨hy, hy'⟩
      exact (h.pack i j hij y y' hy hy').1
    have hmem : (cc.x i, cc.x j) ∈
        closure (Function.support (cc.C i) ×ˢ Function.support (cc.C j)) := by
      rw [closure_prod_eq]
      exact ⟨h.center_mem i, h.center_mem j⟩
    have hm := hclosed.closure_subset_iff.2 hsub hmem
    exact hm
  have hlog := abs_le.1 (show |Real.log (cc.t i / cc.t j)| ≤ 4 * Scales.d₀' g from hs)
  have h1 : Real.exp (-(4 * Scales.d₀' g)) * cc.t j ≤ cc.t i := by
    have := (Real.le_log_iff_exp_le (div_pos hti htj)).1 hlog.1
    rwa [le_div_iff₀ htj] at this
  have h2 : Real.exp (-(4 * Scales.d₀' g)) * cc.t i ≤ cc.t j := by
    have hl : -(4 * Scales.d₀' g) ≤ Real.log (cc.t j / cc.t i) := by
      have e : Real.log (cc.t j / cc.t i) = -Real.log (cc.t i / cc.t j) := by
        rw [Real.log_div htj.ne' hti.ne', Real.log_div hti.ne' htj.ne']
        ring
      rw [e]
      linarith [hlog.2]
    have := (Real.le_log_iff_exp_le (div_pos htj hti)).1 hl
    rwa [le_div_iff₀ hti] at this
  have hmin : Real.exp (-(4 * Scales.d₀' g)) * max (cc.t i) (cc.t j) ≤
      min (cc.t i) (cc.t j) := by
    rcases le_total (cc.t i) (cc.t j) with hle | hle
    · rw [max_eq_right hle, min_eq_left hle]
      exact h1
    · rw [max_eq_left hle, min_eq_right hle]
      exact h2
  have hkey : 1 ≤ Real.exp (-(4 * Scales.d₀' g)) * (Scales.A g / 2) := by
    have e1 : Real.exp (-(4 * Scales.d₀' g)) * Real.exp (4 * Scales.d₀' g) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc (1 : ℝ) = Real.exp (-(4 * Scales.d₀' g)) * Real.exp (4 * Scales.d₀' g) := e1.symm
      _ ≤ Real.exp (-(4 * Scales.d₀' g)) * (Scales.A g / 2) := by gcongr; linarith
  calc (1 : ℝ) ≤ Real.exp (-(4 * Scales.d₀' g)) * (Scales.A g / 2) := hkey
    _ ≤ Real.exp (-(4 * Scales.d₀' g)) * (max (cc.t i) (cc.t j) * dist (cc.x i) (cc.x j)) := by
      gcongr
    _ = Real.exp (-(4 * Scales.d₀' g)) * max (cc.t i) (cc.t j) * dist (cc.x i) (cc.x j) := by
      ring
    _ ≤ min (cc.t i) (cc.t j) * dist (cc.x i) (cc.x j) := by gcongr

/-- **The asymptotics of the coupling of a compact configuration** (lines 1712, 1716–1725). -/
theorem Qsym_asymp {β ν c' : ℝ} {κc : BandConsts} (hg : 0 < g) (h : cc.Hyp g β ν)
    (hsv : cc.SiteVecs g κc) (hPE : PairSiteBounds g (1 / 2) β κc.ρ κc.cξ κc.Cξ c')
    (hν2 : ν ≤ 1 / 2) (hA : 2 * Real.exp (4 * Scales.d₀' g) ≤ Scales.A g)
    (hd : Scales.d₀' g < κc.ρ / 8) {i j : ι} (hij : i ≠ j)
    (hs : sgap cc.t i j ≤ 4 * Scales.d₀' g) {y : ℝ}
    (hy : y ∈ uIcc (Real.log (cc.t i)) (Real.log (cc.t j))) :
    HasDerivAt (cc.Qsym h hsv i j) (cc.Qsym' h hsv i j y) y ∧
      |cc.Qsym h hsv i j y - besselK0 (Real.exp y * dist (cc.x i) (cc.x j))| ≤
        Real.exp (-(c' / g)) * besselK0 (Real.exp y * dist (cc.x i) (cc.x j)) ∧
      |cc.Qsym' h hsv i j y + Real.exp y * dist (cc.x i) (cc.x j) *
          besselK1 (Real.exp y * dist (cc.x i) (cc.x j))| ≤
        Real.exp (-(c' / g)) * (besselK0 (Real.exp y * dist (cc.x i) (cc.x j)) +
          Real.exp y * dist (cc.x i) (cc.x j) *
            besselK1 (Real.exp y * dist (cc.x i) (cc.x j))) := by
  have hpole : ∀ m, pole (cc.C m + 0) = cc.t m := fun m => by
    show pole (cc.C m + 0) = pole (cc.C m)
    rw [add_zero]
  have hti := h.t_pos i
  have htj := h.t_pos j
  have hd0 := Scales.d₀'_pos hg
  have hlog : |Real.log (cc.t i) - Real.log (cc.t j)| < κc.ρ / 2 := by
    have : sgap cc.t i j = |Real.log (cc.t i) - Real.log (cc.t j)| := by
      rw [sgap, Real.log_div hti.ne' htj.ne']
    linarith
  exact pair_coupling_asymp hPE ((cc.siteHyp h i).mono_nu hν2 hg)
    ((cc.siteHyp h j).mono_nu hν2 hg) (cc.physVec h hsv i) (cc.physVec h hsv j)
    (by rw [hpole, hpole]; exact hlog)
    (by rw [hpole, hpole]; exact cc.one_le_min_t_mul_dist h hA hij hs)
    (by rw [hpole]; exact hti) (by rw [hpole]; exact htj) (by rw [hpole, hpole]; exact hy)

/-- The templates of a compact configuration with bounded potential are square integrable:
`0 ≤ C_i ≤ V` and `C_i ∈ L¹`. -/
theorem memLp_C_of_bddAbove {β ν : ℝ} (hg : 0 < g) (hν2 : ν ≤ 1 / 2) (h : cc.Hyp g β ν)
    (hV : BddAbove (Set.range cc.V)) (i : ι) : MemLp (cc.C i) 2 := by
  obtain ⟨b, hb⟩ := hV
  have hC0 : ∀ j y, 0 ≤ cc.C j y := fun j y => (cc.siteHyp h j).core_nonneg y
  have hle : ∀ y, cc.C i y ≤ b := fun y =>
    (Finset.single_le_sum (fun j _ => hC0 j y) (Finset.mem_univ i)).trans
      (hb (Set.mem_range_self y))
  have hm := (cc.siteHyp h i).core_meas
  refine (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2
    (((OneSiteBasic.integrable_core (cc.siteHyp h i) hν2 hg).const_mul b).mono'
      (hm.norm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun y => ?_))
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (hC0 i y), abs_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right (hle y) (hC0 i y)

end CompactConfig

/-- **The coupling of a pair, compact case** (lines 1712, 1716–1725, 1866–1870), for square
integrable templates: `CompactCouplingStatement` with `C_i ∈ L²` among the hypotheses. -/
theorem CompactConfig.band_coupling_of_memLp :
    ∀ β : ℝ, 0 < β → ∀ κc : BandConsts, 0 < κc.ρ → κc.ρ ≤ 1 → 0 < κc.cξ → 0 < κc.Cξ →
    ∃ c' : ℝ, 0 < c' ∧ ∀ ν : ℝ, 0 < ν → ν ≤ 1 / 2 →
    ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (cc : CompactConfig ι), cc.Hyp g β ν →
      cc.SiteVecs g κc → (∀ i, MemLp (cc.C i) 2) → ∃ Qp Qp' : ι → ι → ℝ → ℝ,
        (∀ (n : ℤ) (k l : Fin (cc.bandSites g n).nAct), k ≠ l → ∀ x : ℝ,
          |x| < 7 / 10 * Scales.d₀' g →
          (cc.bandSites g n).Qm κc x k l =
            (Qp ((cc.bandSites g n).site k) ((cc.bandSites g n).site l)
              (Scales.d₀' g * n + x) : ℂ)) ∧
        (∀ i j y, Qp i j y = Qp j i y) ∧
        ∀ i j, i ≠ j → sgap cc.t i j ≤ 4 * Scales.d₀' g →
          ∀ y ∈ uIcc (Real.log (cc.t i)) (Real.log (cc.t j)),
            HasDerivAt (Qp i j) (Qp' i j y) y ∧
            |Qp i j y - besselK0 (Real.exp y * dist (cc.x i) (cc.x j))| ≤
              Real.exp (-(c' / g)) * besselK0 (Real.exp y * dist (cc.x i) (cc.x j)) ∧
            |Qp' i j y + Real.exp y * dist (cc.x i) (cc.x j) *
                besselK1 (Real.exp y * dist (cc.x i) (cc.x j))| ≤
              Real.exp (-(c' / g)) * (besselK0 (Real.exp y * dist (cc.x i) (cc.x j)) +
                Real.exp y * dist (cc.x i) (cc.x j) *
                  besselK1 (Real.exp y * dist (cc.x i) (cc.x j))) := by
  intro β hβ κc hρ hρ1 hcξ hCξ
  obtain ⟨c', hc', hPE⟩ := pairEntry_site (C := κc.Cξ) hρ hρ1 hβ hcξ one_half_pos le_rfl
  refine ⟨c', hc', fun ν hν hν2 => ?_⟩
  have hd : ∀ᶠ g in 𝓝[>] (0 : ℝ), Scales.d₀' g < κc.ρ / 8 := by
    have ht := (Real.continuousAt_rpow_const 0 (30 / 1000 : ℝ) (Or.inr (by norm_num))).tendsto
    rw [Real.zero_rpow (by norm_num)] at ht
    exact (ht.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by positivity))
  filter_upwards [self_mem_nhdsWithin, hPE, hd, Scales.tendsto_A.eventually_ge_atTop 4]
    with g (hg : 0 < g) hPEg hdg hA
  intro ι _ cc h hsv hL2
  have hd0 := Scales.d₀'_pos hg
  have hA' : 2 * Real.exp (4 * Scales.d₀' g) ≤ Scales.A g := by
    have h1 : Real.exp (4 * Scales.d₀' g) ≤ Real.exp (1 / 2) :=
      Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have h3 : Real.exp (1 / 2) < 2 := by
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2)]
    linarith
  exact ⟨cc.Qsym h hsv, cc.Qsym' h hsv,
    fun n k l hkl x hx => cc.Qm_eq_Qsym h hsv hL2 (by linarith) n hkl hx,
    cc.Qsym_comm h hsv,
    fun i j hij hs y hy => cc.Qsym_asymp hg h hsv hPEg hν2 hA' hdg hij hs hy⟩

/-- **The coupling of a pair, compact case**, for bounded potentials: `CompactCouplingStatement`
with `V` bounded above among the hypotheses. -/
theorem CompactConfig.band_coupling_of_bddAbove :
    ∀ β : ℝ, 0 < β → ∀ κc : BandConsts, 0 < κc.ρ → κc.ρ ≤ 1 → 0 < κc.cξ → 0 < κc.Cξ →
    ∃ c' : ℝ, 0 < c' ∧ ∀ ν : ℝ, 0 < ν → ν ≤ 1 / 2 →
    ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (cc : CompactConfig ι), cc.Hyp g β ν →
      cc.SiteVecs g κc → BddAbove (Set.range cc.V) → ∃ Qp Qp' : ι → ι → ℝ → ℝ,
        (∀ (n : ℤ) (k l : Fin (cc.bandSites g n).nAct), k ≠ l → ∀ x : ℝ,
          |x| < 7 / 10 * Scales.d₀' g →
          (cc.bandSites g n).Qm κc x k l =
            (Qp ((cc.bandSites g n).site k) ((cc.bandSites g n).site l)
              (Scales.d₀' g * n + x) : ℂ)) ∧
        (∀ i j y, Qp i j y = Qp j i y) ∧
        ∀ i j, i ≠ j → sgap cc.t i j ≤ 4 * Scales.d₀' g →
          ∀ y ∈ uIcc (Real.log (cc.t i)) (Real.log (cc.t j)),
            HasDerivAt (Qp i j) (Qp' i j y) y ∧
            |Qp i j y - besselK0 (Real.exp y * dist (cc.x i) (cc.x j))| ≤
              Real.exp (-(c' / g)) * besselK0 (Real.exp y * dist (cc.x i) (cc.x j)) ∧
            |Qp' i j y + Real.exp y * dist (cc.x i) (cc.x j) *
                besselK1 (Real.exp y * dist (cc.x i) (cc.x j))| ≤
              Real.exp (-(c' / g)) * (besselK0 (Real.exp y * dist (cc.x i) (cc.x j)) +
                Real.exp y * dist (cc.x i) (cc.x j) *
                  besselK1 (Real.exp y * dist (cc.x i) (cc.x j))) := by
  intro β hβ κc hρ hρ1 hcξ hCξ
  obtain ⟨c', hc', H⟩ := CompactConfig.band_coupling_of_memLp β hβ κc hρ hρ1 hcξ hCξ
  refine ⟨c', hc', fun ν hν hν2 => ?_⟩
  filter_upwards [H ν hν hν2, self_mem_nhdsWithin] with g hH (hg : 0 < g)
  intro ι _ cc h hsv hV
  exact hH ι cc h hsv (cc.memLp_C_of_bddAbove hg hν2 h hV)

/-- **The coupling of a pair, compact case** (lines 1712, 1716–1725, 1866–1870):
`CompactCouplingStatement`, the potential being bounded (`CompactConfig.Hyp.V_bdd`). -/
theorem CompactConfig.band_coupling_main : CompactCouplingStatement := by
  intro β hβ κc hρ hρ1 hcξ hCξ
  obtain ⟨c', hc', H⟩ := CompactConfig.band_coupling_of_bddAbove β hβ κc hρ hρ1 hcξ hCξ
  refine ⟨c', hc', fun ν hν hν2 => ?_⟩
  filter_upwards [H ν hν hν2] with g hH
  intro ι _ cc h hsv
  exact hH ι cc h hsv h.V_bdd

end LTSmallExp.Comparison
