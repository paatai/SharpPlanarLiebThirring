import LTSmallExp.Comparison.Reduction.BandDataHypDefs
import LTSmallExp.Comparison.Reduction.SiteMove
import LTSmallExp.Comparison.TraceExp.PairEntry
import LTSmallExp.Comparison.TraceExp.SummationPole
import LTSmallExp.Comparison.TraceExp.ElimCountReal
import LTSmallExp.Comparison.TraceExp.ElimColBS

/-!
# Section 9: the coupling of a pair of active sites

(paper, lines 1241, 1450, 1716–1725, 1866–1870.) The site vectors are constructed in native units
(`Config.SiteVecs`). Moved to physical units (`SiteVector.move`, `y ↦ t_i(y − x_i)`) they give one
entry `Q_ij(y)` of each pair, a function of the physical log-momentum `y`; moved further to the
units of the band `κ` they give the band coordinates `ξ̂_i` of `BandSites.xi`. On the real axis
`2π⟨f_i, G(e^{2x}) f_j⟩ = Q_ij(x + log κ)` (`BandSites.Qm_eq_pairEntry`), and `pairEntry_site`
gives the asymptotics of `Q_ij` on the segment between the log-poles of the pair. Everything up
to the last section is stated for `BandSites` or for a pair of sites, so that it serves the
configurations and the compact configurations alike.

* `BandSites.VecHyp`: positive momenta, nonzero poles, site vectors of the native wells.
* `BandSites.physVec`, `BandSites.bandVec`: the site vector of a site in physical and in band
  units; `BandSites.xi_eq`, `BandSites.actSrc_eq`: the band coordinate and the active source are
  those of `bandVec`; `BandSites.pairEntry_bandVec`: the entries in the two units.
* `two_pi_inner_freeResC_eq_pairEntry`: on the real axis `2π⟨f_i, G(e^{2x}) f_j⟩` is the entry.
* `BandSites.Qm_eq_pairEntry`, `BandSites.Qm_symm_ofReal`: the band entries on the real axis.
* `BandSites.Qsym`: the coupling, the average of the entries of the two orderings of a pair;
  `BandSites.Qm_eq_Qsym`, `BandSites.Qm_eq_Qsym_of_active`: `Q_kl(x) = Q_ij(log κ + x)`.
* `PairSiteBounds`, `pair_coupling_asymp`: the asymptotics of the coupling of a pair of sites.
* `Config.Qm_eq_Qsym`, `Config.Qsym_asymp`, `band_coupling_aux`: `CouplingStatement`.
-/

open MeasureTheory Set Metric Filter Topology
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L2 L2C complexL2 freeKernel rescale besselK0 besselK1)
open PairEntry (reSrc src_ofReal two_pi_mul_pairC_ofReal coupling couplingK)
open ElimReal (coeFn_conjL2' inner_complexL2_complexL2)

/-! ### Complexified real functions -/

theorem toL2CFun_eq {f : Plane → ℂ} (hf : MemLp f 2) : toL2CFun f = hf.toLp f := by
  rw [toL2CFun, dite_eq_left hf]

theorem coeFn_toL2CFun {f : Plane → ℂ} (hf : MemLp f 2) :
    (toL2CFun f : Plane → ℂ) =ᵐ[volume] f := by
  rw [toL2CFun_eq hf]
  exact hf.coeFn_toLp

theorem toL2CFun_ofReal {f : Plane → ℝ} (hf : MemLp f 2) :
    toL2CFun (fun y => (f y : ℂ)) = complexL2 (hf.toLp f) := by
  have hf' : MemLp (fun y => (f y : ℂ)) 2 volume := hf.ofReal
  refine Lp.ext ?_
  filter_upwards [coeFn_toL2CFun hf', LTFixedRank.coeFn_complexL2 (hf.toLp f),
    hf.coeFn_toLp] with y h1 h2 h3
  rw [h1, h2, h3]

theorem conjL2_complexL2 (f : L2) : conjL2 (complexL2 f) = complexL2 f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_conjL2' (complexL2 f), LTFixedRank.coeFn_complexL2 f] with y h1 h2
  rw [h1, h2, Complex.conj_ofReal]

/-! ### Pairs on the real axis -/

section Pair

variable {g ρ c C ρ' c' C' : ℝ} {Yi Yj : Plane → ℝ}

/-- On the real axis the entry of a pair is the real coupling of the real sources. -/
theorem pairEntry_ofReal (svi : SiteVector g Yi ρ c C) (svj : SiteVector g Yj ρ' c' C') {x : ℝ}
    (hi : (x : ℂ) ∈ siteDisk Yi ρ) (hj : (x : ℂ) ∈ siteDisk Yj ρ') :
    pairEntry svi svj x = (coupling (Real.exp x) (reSrc svi x) (reSrc svj x) : ℂ) := by
  rw [pairEntry, src_ofReal svi hi, src_ofReal svj hj, ← Complex.ofReal_exp,
    two_pi_mul_pairC_ofReal]

theorem memLp_reSrc {Y : Plane → ℝ} (sv : SiteVector g Y ρ c C) {x : ℝ}
    (hx : (x : ℂ) ∈ siteDisk Y ρ) (hd : MemLp (dens Y) 2) : MemLp (reSrc sv x) 2 := by
  refine (hd.const_mul C).of_le
    ((Complex.measurable_re.comp (sv.measurable _)).aestronglyMeasurable.mul
      hd.aestronglyMeasurable)
    (Eventually.of_forall fun y => ?_)
  have hb := sv.bound _ hx y
  have hC : 0 ≤ C := (norm_nonneg _).trans hb
  rw [reSrc, norm_mul, norm_mul, Real.norm_of_nonneg hC, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm _).trans hb) (norm_nonneg _)

/-- **On the real axis, `2π⟨f_i, G(e^{2x}) f_j⟩` is the entry of the pair** (line 1241). -/
theorem two_pi_inner_freeResC_eq_pairEntry (svi : SiteVector g Yi ρ c C)
    (svj : SiteVector g Yj ρ' c' C') {x : ℝ} (hi : (x : ℂ) ∈ siteDisk Yi ρ)
    (hj : (x : ℂ) ∈ siteDisk Yj ρ') (hmi : MemLp (reSrc svi x) 2) (hmj : MemLp (reSrc svj x) 2) :
    ((2 * Real.pi : ℝ) : ℂ) * ⟪toL2CFun (svi.src x),
      freeResC (Complex.exp (2 * x)) (toL2CFun (svj.src x))⟫_ℂ = pairEntry svi svj x := by
  rw [pairEntry_ofReal svi svj hi hj, src_ofReal svi hi, src_ofReal svj hj, toL2CFun_ofReal hmi,
    toL2CFun_ofReal hmj, freeResC_exp_complexL2, inner_complexL2_complexL2, ← Complex.ofReal_mul]
  congr 1
  rw [MeasureTheory.L2.inner_def, coupling, couplingK, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hmi.coeFn_toLp, resolvent_zero_ae_eq (Real.exp_pos x) (hmj.toLp _)]
    with y h1 h2
  have h3 : ∫ w, freeKernel (Real.exp x) (y - w) * (hmj.toLp (reSrc svj x) : Plane → ℝ) w =
      (2 * Real.pi)⁻¹ * ∫ w, besselK0 (Real.exp x * dist y w) * reSrc svj x w := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hmj.coeFn_toLp] with w hw
    rw [hw, freeKernel, dist_eq_norm]
    ring
  simp only [RCLike.inner_apply, conj_trivial]
  rw [h1, h2, h3]
  field_simp

end Pair

/-! ### The site vectors of a band -/

namespace BandSites

variable {ι : Type*} [Fintype ι] (S : BandSites ι) {κc : BandConsts}

/-- What the band coordinates need of the sites: positive band and nominal momenta, nonzero
poles, and site vectors of the native wells with the constants of `κc`. -/
structure VecHyp (S : BandSites ι) (κc : BandConsts) : Prop where
  κ_pos : 0 < S.κ
  t_pos : ∀ i, 0 < S.t i
  pole_ne : ∀ i, pole (S.Y i) ≠ 0
  vecs : ∀ i, Nonempty
    (SiteVector S.g (nativeWell (S.t i) (S.x i) (S.C i) (S.σ i)) κc.ρ κc.cξ κc.Cξ)

omit [Fintype ι] in
theorem nativeWell_eq (t : ℝ) (x : Plane) (C σ : Plane → ℝ) :
    nativeWell t x C σ = rescale t x (C + σ) :=
  (OneSiteBasic.rescale_add t x C σ).symm

omit [Fintype ι] in
theorem bs_eq_rescale (W : Plane → ℝ) : S.bs W = rescale S.κ 0 W := by
  funext y
  simp only [bs, Config.bandScale, rescale, zero_add, inv_pow]

omit [Fintype ι] in
theorem eq_rescale_bs (hκ : 0 < S.κ) (W : Plane → ℝ) : W = rescale S.κ⁻¹ 0 (S.bs W) := by
  funext y
  simp only [bs, Config.bandScale, rescale, zero_add, inv_inv, smul_smul,
    inv_mul_cancel₀ hκ.ne', one_smul]
  field_simp

omit [Fintype ι] in
theorem pole_bs (hκ : 0 < S.κ) (W : Plane → ℝ) : pole (S.bs W) = S.κ⁻¹ * pole W := by
  rw [bs_eq_rescale, pole_rescale hκ]

/-- The site vector of `i` in physical units: the site vector of the native well moved by
`y ↦ t_i(y − x_i)`, `z ↦ z − log t_i`. -/
def physVec (h : S.VecHyp κc) (i : ι) : SiteVector S.g (S.Y i) κc.ρ κc.cξ κc.Cξ :=
  (h.vecs i).some.move (h.t_pos i) (S.x i) (nativeWell_eq _ _ _ _) (h.pole_ne i)

/-- The site vector of `i` in the units of the band, `ξ̂(z)(y) = ξ(z + log κ)(y/κ)`. -/
def bandVec (h : S.VecHyp κc) (i : ι) : SiteVector S.g (S.bs (S.Y i)) κc.ρ κc.cξ κc.Cξ :=
  (S.physVec h i).move (inv_pos.2 h.κ_pos) 0 (S.eq_rescale_bs h.κ_pos _)
    (by rw [S.pole_bs h.κ_pos]; exact mul_ne_zero (inv_ne_zero h.κ_pos.ne') (h.pole_ne i))

omit [Fintype ι] in
/-- The band coordinate `ξ̂_i` of `BandSites.xi` is that of the band-unit site vector. -/
theorem xi_eq (h : S.VecHyp κc) (i : ι) (z : ℂ) (y : Plane) :
    S.xi κc i z y = (S.bandVec h i).ξ z y := by
  have h1 : z + ((Real.log (S.κ / S.t i) : ℝ) : ℂ) =
      z - ((Real.log S.κ⁻¹ : ℝ) : ℂ) - ((Real.log (S.t i) : ℝ) : ℂ) := by
    rw [Real.log_div h.κ_pos.ne' (h.t_pos i).ne', Real.log_inv]
    push_cast
    ring
  have h2 : (S.t i / S.κ) • y - S.t i • S.x i = S.t i • (S.κ⁻¹ • (y - 0) - S.x i) := by
    rw [sub_zero, smul_sub, smul_smul, div_eq_mul_inv]
  rw [xi, nativeXi, dite_eq_left (h.vecs i), h1, h2]
  rfl

omit [Fintype ι] in
theorem actSrc_eq (h : S.VecHyp κc) (i : ι) (z : ℂ) :
    S.actSrc κc i z = toL2CFun ((S.bandVec h i).src z) := by
  rw [actSrc]
  congr 1
  funext y
  rw [S.xi_eq h]
  rfl

omit [Fintype ι] in
/-- The entries of a pair in band units and in physical units. -/
theorem pairEntry_bandVec (h : S.VecHyp κc) (i j : ι) (z : ℂ) :
    pairEntry (S.bandVec h i) (S.bandVec h j) z =
      pairEntry (S.physVec h i) (S.physVec h j) (z + (Real.log S.κ : ℂ)) := by
  simp only [bandVec]
  rw [SiteVector.pairEntry_move, Real.log_inv, Complex.ofReal_neg, sub_neg_eq_add]

omit [Fintype ι] in
theorem mem_siteDisk_bs (h : S.VecHyp κc) (i : ι) {x r : ℝ} :
    (x : ℂ) ∈ siteDisk (S.bs (S.Y i)) r ↔
      |x - (Real.log (pole (S.Y i)) - Real.log S.κ)| < r := by
  rw [siteDisk, mem_ball, Complex.dist_of_im_eq (by rw [Complex.ofReal_im, Complex.ofReal_im]),
    Complex.ofReal_re, Complex.ofReal_re, Real.dist_eq, S.pole_bs h.κ_pos,
    Real.log_mul (inv_ne_zero h.κ_pos.ne') (h.pole_ne i), Real.log_inv, neg_add_eq_sub]

omit [Fintype ι] in
/-- **The band entries on the real axis** (lines 1241, 1450, 1724): for `k ≠ l` and `x` in the
band-unit disks of both sites, `Q_kl(x) = Q_ij(x + log κ)` with the entry of the pair of
physical site vectors. -/
theorem Qm_eq_pairEntry (h : S.VecHyp κc) {k l : Fin S.nAct} (hkl : k ≠ l) {x : ℝ}
    (hk : (x : ℂ) ∈ siteDisk (S.bs (S.Y (S.site k))) κc.ρ)
    (hl : (x : ℂ) ∈ siteDisk (S.bs (S.Y (S.site l))) κc.ρ)
    (hmk : MemLp (reSrc (S.bandVec h (S.site k)) x) 2)
    (hml : MemLp (reSrc (S.bandVec h (S.site l)) x) 2) :
    S.Qm κc x k l =
      pairEntry (S.physVec h (S.site k)) (S.physVec h (S.site l)) (x + (Real.log S.κ : ℂ)) := by
  rw [Qm, Matrix.of_apply, ite_eq_right hkl, Complex.conj_ofReal, S.actSrc_eq h, S.actSrc_eq h,
    two_pi_inner_freeResC_eq_pairEntry _ _ hk hl hmk hml, S.pairEntry_bandVec h]

omit [Fintype ι] in
theorem conjL2_actSrc (h : S.VecHyp κc) (i : ι) {x : ℝ}
    (hi : (x : ℂ) ∈ siteDisk (S.bs (S.Y i)) κc.ρ) (hm : MemLp (reSrc (S.bandVec h i) x) 2) :
    conjL2 (S.actSrc κc i x) = S.actSrc κc i x := by
  rw [S.actSrc_eq h, src_ofReal _ hi, toL2CFun_ofReal hm, conjL2_complexL2]

omit [Fintype ι] in
/-- On the real axis the band matrix `Q` is symmetric. -/
theorem Qm_symm_ofReal (h : S.VecHyp κc) {k l : Fin S.nAct} {x : ℝ}
    (hk : (x : ℂ) ∈ siteDisk (S.bs (S.Y (S.site k))) κc.ρ)
    (hl : (x : ℂ) ∈ siteDisk (S.bs (S.Y (S.site l))) κc.ρ)
    (hmk : MemLp (reSrc (S.bandVec h (S.site k)) x) 2)
    (hml : MemLp (reSrc (S.bandVec h (S.site l)) x) 2) :
    S.Qm κc x k l = S.Qm κc x l k := by
  by_cases hkl : k = l
  · rw [hkl]
  have e : ⟪S.actSrc κc (S.site k) x,
        freeResC (Complex.exp (2 * x)) (S.actSrc κc (S.site l) x)⟫_ℂ =
      ⟪S.actSrc κc (S.site l) x,
        freeResC (Complex.exp (2 * x)) (S.actSrc κc (S.site k) x)⟫_ℂ := by
    have := ElimCol.inner_conjL2_freeResC_comm (Complex.exp (2 * x))
      (S.actSrc κc (S.site k) x) (S.actSrc κc (S.site l) x)
    rwa [S.conjL2_actSrc h _ hk hmk, S.conjL2_actSrc h _ hl hml] at this
  rw [Qm, Matrix.of_apply, Matrix.of_apply, ite_eq_right hkl, ite_eq_right (Ne.symm hkl),
    Complex.conj_ofReal, e]

/-- The coupling `Q_ij(y)` of the sites `i, j` at the physical log-momentum `y`: the average of
the real entries of the two orderings of the pair of physical site vectors. -/
def Qsym (h : S.VecHyp κc) (i j : ι) (y : ℝ) : ℝ :=
  (pairEntryRe (S.physVec h i) (S.physVec h j) y +
    pairEntryRe (S.physVec h j) (S.physVec h i) y) / 2

omit [Fintype ι] in
theorem ofReal_mem_siteDisk_bs (h : S.VecHyp κc) {i : ι} {x a b r : ℝ} (hx : |x| < a)
    (hi : |Real.log (pole (S.Y i) / S.κ)| ≤ b) (hab : a + b ≤ r) :
    (x : ℂ) ∈ siteDisk (S.bs (S.Y i)) r := by
  rw [S.mem_siteDisk_bs h, ← Real.log_div (h.pole_ne i) h.κ_pos.ne']
  calc |x - Real.log (pole (S.Y i) / S.κ)| ≤ |x| + |Real.log (pole (S.Y i) / S.κ)| :=
        abs_sub _ _
    _ < a + b := add_lt_add_of_lt_of_le hx hi
    _ ≤ r := hab

omit [Fintype ι] in
/-- **The band entries on the real axis** (lines 1241, 1450, 1724): for `k ≠ l` and `x` in the
band-unit disks of both sites, `Q_kl(x)` is the coupling of the pair at `log κ + x`. -/
theorem Qm_eq_Qsym (h : S.VecHyp κc) {k l : Fin S.nAct} (hkl : k ≠ l) {x : ℝ}
    (hk : (x : ℂ) ∈ siteDisk (S.bs (S.Y (S.site k))) κc.ρ)
    (hl : (x : ℂ) ∈ siteDisk (S.bs (S.Y (S.site l))) κc.ρ)
    (hdk : MemLp (dens (S.bs (S.Y (S.site k)))) 2)
    (hdl : MemLp (dens (S.bs (S.Y (S.site l)))) 2) :
    S.Qm κc x k l = (S.Qsym h (S.site k) (S.site l) (Real.log S.κ + x) : ℂ) := by
  have hmk := memLp_reSrc (S.bandVec h (S.site k)) hk hdk
  have hml := memLp_reSrc (S.bandVec h (S.site l)) hl hdl
  have e1 := S.Qm_eq_pairEntry h hkl hk hl hmk hml
  have e2 := S.Qm_eq_pairEntry h (Ne.symm hkl) hl hk hml hmk
  have e3 := S.Qm_symm_ofReal h hk hl hmk hml
  have hre : (pairEntry (S.physVec h (S.site k)) (S.physVec h (S.site l))
      (x + (Real.log S.κ : ℂ))).im = 0 := by
    rw [← S.pairEntry_bandVec h, pairEntry_ofReal _ _ hk hl, Complex.ofReal_im]
  have hq : pairEntry (S.physVec h (S.site l)) (S.physVec h (S.site k))
      (x + (Real.log S.κ : ℂ)) =
      pairEntry (S.physVec h (S.site k)) (S.physVec h (S.site l)) (x + (Real.log S.κ : ℂ)) := by
    rw [← e2, ← e3, e1]
  have hpt : ((Real.log S.κ + x : ℝ) : ℂ) = (x : ℂ) + (Real.log S.κ : ℂ) := by
    push_cast
    ring
  rw [e1, Qsym, pairEntryRe, pairEntryRe, hpt, hq, add_self_div_two]
  exact Complex.ext rfl (by rw [hre, Complex.ofReal_im])

omit [Fintype ι] in
/-- The band entries of active sites: if the poles of `BandSites` are those of the wells, the
active sites are within `2d` of the band in log-momentum, and `2.7 d ≤ ρ`, then for `|x| < 0.7 d`
the point `x` lies in the band-unit disks of all active sites. -/
theorem Qm_eq_Qsym_of_active (h : S.VecHyp κc) (hpl : ∀ i, S.pl i = pole (S.Y i))
    (hact : ∀ i ∈ S.active, |Real.log (S.pl i / S.κ)| ≤ 2 * Scales.d₀' S.g)
    (hρ : 27 / 10 * Scales.d₀' S.g ≤ κc.ρ) (hdens : ∀ i, MemLp (dens (S.bs (S.Y i))) 2)
    {k l : Fin S.nAct} (hkl : k ≠ l) {x : ℝ} (hx : |x| < 7 / 10 * Scales.d₀' S.g) :
    S.Qm κc x k l = (S.Qsym h (S.site k) (S.site l) (Real.log S.κ + x) : ℂ) := by
  have hdisk : ∀ m : Fin S.nAct, (x : ℂ) ∈ siteDisk (S.bs (S.Y (S.site m))) κc.ρ := by
    intro m
    have hm : |Real.log (S.pl (S.site m) / S.κ)| ≤ 2 * Scales.d₀' S.g := hact _ (S.enum m).2
    rw [hpl] at hm
    exact S.ofReal_mem_siteDisk_bs h hx hm (by linarith)
  exact S.Qm_eq_Qsym h hkl (hdisk k) (hdisk l) (hdens _) (hdens _)

end BandSites

/-! ### The coupling of a pair of sites -/

/-- The conclusion of `pairEntry_site` at the coupling `g`. -/
def PairSiteBounds (g ν β ρ c C c' : ℝ) : Prop :=
  ∀ (ti tj : ℝ) (xi xj : Plane) (Cci σi Ccj σj : Plane → ℝ),
    SiteHyp g ν β ti xi Cci σi → SiteHyp g ν β tj xj Ccj σj →
    ∀ (svi : SiteVector g (Cci + σi) ρ c C) (svj : SiteVector g (Ccj + σj) ρ c C),
    |Real.log (pole (Cci + σi)) - Real.log (pole (Ccj + σj))| < ρ / 2 →
    1 ≤ Real.exp (min (Real.log (pole (Cci + σi))) (Real.log (pole (Ccj + σj)))) *
      dist xi xj →
    ∀ y ∈ uIcc (Real.log (pole (Cci + σi))) (Real.log (pole (Ccj + σj))),
      (pairEntry svi svj y).im = 0 ∧
      HasDerivAt (pairEntryRe svi svj) (deriv (pairEntryRe svi svj) y) y ∧
      |pairEntryRe svi svj y - besselK0 (Real.exp y * dist xi xj)| ≤
        Real.exp (-(c' / g)) * besselK0 (Real.exp y * dist xi xj) ∧
      |deriv (pairEntryRe svi svj) y +
          Real.exp y * dist xi xj * besselK1 (Real.exp y * dist xi xj)| ≤
        Real.exp (-(c' / g)) * (besselK0 (Real.exp y * dist xi xj) +
          Real.exp y * dist xi xj * besselK1 (Real.exp y * dist xi xj))

theorem abs_avg_sub_le {a b K e : ℝ} (ha : |a - K| ≤ e) (hb : |b - K| ≤ e) :
    |(a + b) / 2 - K| ≤ e := by
  rw [abs_le] at ha hb ⊢
  constructor <;> linarith

theorem abs_avg_add_le {a b K e : ℝ} (ha : |a + K| ≤ e) (hb : |b + K| ≤ e) :
    |(a + b) / 2 + K| ≤ e := by
  rw [abs_le] at ha hb ⊢
  constructor <;> linarith

/-- **The coupling of a pair of sites** (lines 1716–1725, 1866–1870): the average of the real
entries of the two orderings of a pair of site vectors has the asymptotics of `pairEntry_site`
on the segment between the log-poles. -/
theorem pair_coupling_asymp {g ν β ρ c C c' : ℝ} (hPE : PairSiteBounds g ν β ρ c C c')
    {ti tj : ℝ} {xi xj : Plane} {Cci σi Ccj σj : Plane → ℝ}
    (hHi : SiteHyp g ν β ti xi Cci σi) (hHj : SiteHyp g ν β tj xj Ccj σj)
    (svi : SiteVector g (Cci + σi) ρ c C) (svj : SiteVector g (Ccj + σj) ρ c C)
    (hlog : |Real.log (pole (Cci + σi)) - Real.log (pole (Ccj + σj))| < ρ / 2)
    (hsep : 1 ≤ min (pole (Cci + σi)) (pole (Ccj + σj)) * dist xi xj)
    (hpi : 0 < pole (Cci + σi)) (hpj : 0 < pole (Ccj + σj)) {y : ℝ}
    (hy : y ∈ uIcc (Real.log (pole (Cci + σi))) (Real.log (pole (Ccj + σj)))) :
    HasDerivAt (fun y => (pairEntryRe svi svj y + pairEntryRe svj svi y) / 2)
        ((deriv (pairEntryRe svi svj) y + deriv (pairEntryRe svj svi) y) / 2) y ∧
      |(pairEntryRe svi svj y + pairEntryRe svj svi y) / 2 -
          besselK0 (Real.exp y * dist xi xj)| ≤
        Real.exp (-(c' / g)) * besselK0 (Real.exp y * dist xi xj) ∧
      |(deriv (pairEntryRe svi svj) y + deriv (pairEntryRe svj svi) y) / 2 +
          Real.exp y * dist xi xj * besselK1 (Real.exp y * dist xi xj)| ≤
        Real.exp (-(c' / g)) * (besselK0 (Real.exp y * dist xi xj) +
          Real.exp y * dist xi xj * besselK1 (Real.exp y * dist xi xj)) := by
  have hexp : Real.exp (min (Real.log (pole (Cci + σi))) (Real.log (pole (Ccj + σj)))) =
      min (pole (Cci + σi)) (pole (Ccj + σj)) := by
    rw [Real.exp_monotone.map_min, Real.exp_log hpi, Real.exp_log hpj]
  obtain ⟨-, hd1, hK1, hD1⟩ := hPE ti tj xi xj Cci σi Ccj σj hHi hHj svi svj hlog
    (by rw [hexp]; exact hsep) y hy
  obtain ⟨-, hd2, hK2, hD2⟩ := hPE tj ti xj xi Ccj σj Cci σi hHj hHi svj svi
    (by rw [abs_sub_comm]; exact hlog) (by rw [min_comm, hexp, dist_comm]; exact hsep) y
    (by rw [uIcc_comm]; exact hy)
  rw [dist_comm xj xi] at hK2 hD2
  exact ⟨(hd1.add hd2).div_const 2, abs_avg_sub_le hK1 hK2, abs_avg_add_le hD1 hD2⟩

/-! ### Configurations -/

theorem SiteHyp.mono_nu {g ν ν' β t : ℝ} {x : Plane} {C σ : Plane → ℝ}
    (H : SiteHyp g ν β t x C σ) (hν : ν ≤ ν') (hg : 0 < g) : SiteHyp g ν' β t x C σ :=
  { H with template := H.template.mono hν le_rfl le_rfl hg }

namespace Config

variable {ι : Type*} [Fintype ι] (cfg : Config ι) {g : ℝ}

theorem bandSites_vecHyp {c β ν c₀ CZ : ℝ} {κc : BandConsts} (hg : 0 < g) (hb : cfg.Basic g)
    (hh : cfg.Hyp g c β ν c₀) (hsv : cfg.SiteVecs g κc) (n : ℤ) :
    (cfg.bandSites g c₀ CZ β n).VecHyp κc :=
  ⟨Real.exp_pos _, hb.t_pos, fun i => (Config.pl_pos hg hb hh i).ne', hsv⟩

/-- The site vector of the site `i` in physical units, the same in every band. -/
def physVec {c β ν c₀ : ℝ} {κc : BandConsts} (hg : 0 < g) (hb : cfg.Basic g)
    (hh : cfg.Hyp g c β ν c₀) (hsv : cfg.SiteVecs g κc) (i : ι) :
    SiteVector g (cfg.C g i + cfg.tail g i) κc.ρ κc.cξ κc.Cξ :=
  (hsv i).some.move (hb.t_pos i) (cfg.x i) (BandSites.nativeWell_eq _ _ _ _)
    (Config.pl_pos hg hb hh i).ne'

theorem bandSites_physVec {c β ν c₀ CZ : ℝ} {κc : BandConsts} (hg : 0 < g) (hb : cfg.Basic g)
    (hh : cfg.Hyp g c β ν c₀) (hsv : cfg.SiteVecs g κc) (n : ℤ) (i : ι) :
    (cfg.bandSites g c₀ CZ β n).physVec (cfg.bandSites_vecHyp hg hb hh hsv n) i =
      cfg.physVec hg hb hh hsv i := rfl

/-- The band-unit densities of the wells are square integrable. -/
theorem memLp_dens_bandScale (hb : cfg.Basic g) {κ : ℝ} (hκ : 0 < κ) (i : ι) :
    MemLp (dens (Config.bandScale κ (cfg.Y g i))) 2 := by
  obtain ⟨B, hB⟩ := hb.V_bdd
  have hVB : ∀ y, cfg.V y ≤ B := fun y => hB (mem_range_self y)
  have hY0 : ∀ y, 0 ≤ cfg.Y g i y := cfg.Y_nonneg g hb.V_nonneg i
  have hYV : ∀ y, cfg.Y g i y ≤ cfg.V y := cfg.Y_le_V g hb.V_nonneg i
  have hYc : HasCompactSupport (cfg.Y g i) := by
    refine hb.V_compact.mono fun y hy => ?_
    exact ((lt_of_le_of_ne (hY0 y) (Ne.symm hy)).trans_le (hYV y)).ne'
  have hWc : HasCompactSupport (Config.bandScale κ (cfg.Y g i)) :=
    (hYc.comp_smul (inv_ne_zero hκ.ne')).mul_left (f := fun _ : Plane => (κ ^ 2)⁻¹)
  have hWm : Measurable (Config.bandScale κ (cfg.Y g i)) :=
    measurable_const.mul ((cfg.measurable_Y g hb i).comp (measurable_const_smul _))
  have hW : MemLp (Config.bandScale κ (cfg.Y g i)) 2 := by
    refine hWc.memLp_of_bound hWm.aestronglyMeasurable ((κ ^ 2)⁻¹ * B)
      (Eventually.of_forall fun y => ?_)
    rw [Config.bandScale, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (hY0 _))]
    exact mul_le_mul_of_nonneg_left ((hYV _).trans (hVB _)) (by positivity)
  have e : dens (Config.bandScale κ (cfg.Y g i)) =
      fun y => (mass (Config.bandScale κ (cfg.Y g i)))⁻¹ * Config.bandScale κ (cfg.Y g i) y := by
    funext y
    rw [dens, div_eq_inv_mul]
  rw [e]
  exact hW.const_mul _

/-- **Separation of a pair of comparable poles**: `min(p_i, p_j)|x_i − x_j| ≥ 1` when
`s_ij ≤ 4d ≤ 1/2` and `K ≥ 3` (`Config.Hyp.sep_center`, `|log(p_i/t_i)| ≤ 1/10`). -/
theorem one_le_min_pl_mul_dist {c β ν c₀ : ℝ} (hg : 0 < g) (hb : cfg.Basic g)
    (hh : cfg.Hyp g c β ν c₀)
    (hH : ∀ i, SiteHyp g ν β (cfg.t i) (cfg.x i) (cfg.C g i) (cfg.tail g i))
    (hK : 3 ≤ Scales.K g) (hd : 4 * Scales.d₀' g ≤ 1 / 2) {i j : ι} (hij : i ≠ j)
    (hs : sgap (cfg.pl g) i j ≤ 4 * Scales.d₀' g) :
    1 ≤ min (cfg.pl g i) (cfg.pl g j) * dist (cfg.x i) (cfg.x j) := by
  have key : ∀ a b : ι, a ≠ b → cfg.t a ≤ cfg.t b → sgap (cfg.pl g) a b ≤ 4 * Scales.d₀' g →
      1 ≤ min (cfg.pl g a) (cfg.pl g b) * dist (cfg.x a) (cfg.x b) := by
    intro a b hab htab hsab
    have hpa := Config.pl_pos hg hb hh a
    have hpb := Config.pl_pos hg hb hh b
    have htb := hb.t_pos b
    have hsep := hh.sep_center a b hab htab
    -- `p_b ≥ e^{-1/10} t_b`
    have h1 : Real.exp (-(1 / 10)) * cfg.t b ≤ cfg.pl g b := by
      have hn := (hH b).pole_near
      have hl : -(1 / 10 : ℝ) ≤ Real.log (cfg.pl g b / cfg.t b) := (abs_le.1 hn).1
      have := (Real.le_log_iff_exp_le (div_pos hpb htb)).1 hl
      rwa [le_div_iff₀ htb] at this
    -- `p_a ≥ e^{-4d} p_b`
    have h2 : Real.exp (-(4 * Scales.d₀' g)) * cfg.pl g b ≤ cfg.pl g a := by
      have hl : -(4 * Scales.d₀' g) ≤ Real.log (cfg.pl g a / cfg.pl g b) :=
        (abs_le.1 hsab).1
      have := (Real.le_log_iff_exp_le (div_pos hpa hpb)).1 hl
      rwa [le_div_iff₀ hpb] at this
    have he : Real.exp (-(4 * Scales.d₀' g)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by linarith [Scales.d₀'_pos hg])
    have hmin : Real.exp (-(4 * Scales.d₀' g)) * cfg.pl g b ≤ min (cfg.pl g a) (cfg.pl g b) :=
      le_min h2 (by nlinarith)
    have he2 : (2 / 5 : ℝ) ≤ Real.exp (-(4 * Scales.d₀' g)) * Real.exp (-(1 / 10)) := by
      rw [← Real.exp_add]
      have := Real.add_one_le_exp (-(4 * Scales.d₀' g) + -(1 / 10))
      linarith
    have hdist : Scales.K g / cfg.t b ≤ dist (cfg.x a) (cfg.x b) := hsep
    calc (1 : ℝ) ≤ 2 / 5 * Scales.K g := by linarith
      _ ≤ Real.exp (-(4 * Scales.d₀' g)) * Real.exp (-(1 / 10)) * Scales.K g := by gcongr
      _ = Real.exp (-(4 * Scales.d₀' g)) * (Real.exp (-(1 / 10)) * cfg.t b) *
            (Scales.K g / cfg.t b) := by field_simp
      _ ≤ Real.exp (-(4 * Scales.d₀' g)) * cfg.pl g b * dist (cfg.x a) (cfg.x b) := by
        gcongr
      _ ≤ min (cfg.pl g a) (cfg.pl g b) * dist (cfg.x a) (cfg.x b) := by gcongr
  rcases le_total (cfg.t i) (cfg.t j) with htij | htji
  · exact key i j hij htij hs
  · have hs' : sgap (cfg.pl g) j i ≤ 4 * Scales.d₀' g := by
      have e : sgap (cfg.pl g) j i = sgap (cfg.pl g) i j := by
        rw [sgap, sgap, Real.log_div (Config.pl_pos hg hb hh j).ne'
          (Config.pl_pos hg hb hh i).ne', Real.log_div (Config.pl_pos hg hb hh i).ne'
          (Config.pl_pos hg hb hh j).ne', abs_sub_comm]
      rw [e]
      exact hs
    rw [min_comm, dist_comm]
    exact key j i (Ne.symm hij) htji hs'

/-- The coupling `Q_ij` of a configuration, the same in every band. -/
def Qsym {c β ν c₀ : ℝ} {κc : BandConsts} (hg : 0 < g) (hb : cfg.Basic g)
    (hh : cfg.Hyp g c β ν c₀) (hsv : cfg.SiteVecs g κc) (i j : ι) (y : ℝ) : ℝ :=
  (pairEntryRe (cfg.physVec hg hb hh hsv i) (cfg.physVec hg hb hh hsv j) y +
    pairEntryRe (cfg.physVec hg hb hh hsv j) (cfg.physVec hg hb hh hsv i) y) / 2

/-- The derivative `Q_ij'` of the coupling. -/
def Qsym' {c β ν c₀ : ℝ} {κc : BandConsts} (hg : 0 < g) (hb : cfg.Basic g)
    (hh : cfg.Hyp g c β ν c₀) (hsv : cfg.SiteVecs g κc) (i j : ι) (y : ℝ) : ℝ :=
  (deriv (pairEntryRe (cfg.physVec hg hb hh hsv i) (cfg.physVec hg hb hh hsv j)) y +
    deriv (pairEntryRe (cfg.physVec hg hb hh hsv j) (cfg.physVec hg hb hh hsv i)) y) / 2

theorem Qsym_comm {c β ν c₀ : ℝ} {κc : BandConsts} (hg : 0 < g) (hb : cfg.Basic g)
    (hh : cfg.Hyp g c β ν c₀) (hsv : cfg.SiteVecs g κc) (i j : ι) (y : ℝ) :
    cfg.Qsym hg hb hh hsv i j y = cfg.Qsym hg hb hh hsv j i y := by
  rw [Qsym, Qsym, add_comm]

theorem bandSites_active {c₀ CZ β : ℝ} (n : ℤ) {i : ι}
    (hi : i ∈ (cfg.bandSites g c₀ CZ β n).active) :
    |Real.log ((cfg.bandSites g c₀ CZ β n).pl i / (cfg.bandSites g c₀ CZ β n).κ)| ≤
      2 * Scales.d₀' (cfg.bandSites g c₀ CZ β n).g := by
  classical
  change i ∈ cfg.active g (bandMom g n) at hi
  rw [Config.active, Finset.mem_filter] at hi
  exact hi.2

/-- **The band entries of a configuration** (lines 1241, 1450, 1724): for active `k ≠ l` of the
band `n` and `|x| < 0.7 d`, `Q_kl(x) = Q_ij(dn + x)`. -/
theorem Qm_eq_Qsym {c β ν c₀ CZ : ℝ} {κc : BandConsts} (hg : 0 < g) (hb : cfg.Basic g)
    (hh : cfg.Hyp g c β ν c₀) (hsv : cfg.SiteVecs g κc) (hρ : 27 / 10 * Scales.d₀' g ≤ κc.ρ)
    (n : ℤ) {k l : Fin (cfg.bandSites g c₀ CZ β n).nAct} (hkl : k ≠ l) {x : ℝ}
    (hx : |x| < 7 / 10 * Scales.d₀' g) :
    (cfg.bandSites g c₀ CZ β n).Qm κc x k l =
      (cfg.Qsym hg hb hh hsv ((cfg.bandSites g c₀ CZ β n).site k)
        ((cfg.bandSites g c₀ CZ β n).site l) (Scales.d₀' g * n + x) : ℂ) := by
  have hv := cfg.bandSites_vecHyp (c₀ := c₀) (CZ := CZ) hg hb hh hsv n
  have hκ : Real.log (cfg.bandSites g c₀ CZ β n).κ = Scales.d₀' g * n := Real.log_exp _
  rw [(cfg.bandSites g c₀ CZ β n).Qm_eq_Qsym_of_active hv (fun _ => rfl)
    (fun _ hi => cfg.bandSites_active n hi) hρ
    (fun i => cfg.memLp_dens_bandScale hb hv.κ_pos i) hkl hx, hκ]
  rfl

/-- **The asymptotics of the coupling of a configuration** (lines 1716–1725). -/
theorem Qsym_asymp {c β ν c₀ c' : ℝ} {κc : BandConsts} (hg : 0 < g) (hb : cfg.Basic g)
    (hh : cfg.Hyp g c β ν c₀) (hsv : cfg.SiteVecs g κc)
    (hPE : PairSiteBounds g (1 / 2) β κc.ρ κc.cξ κc.Cξ c')
    (hH : ∀ i, SiteHyp g ν β (cfg.t i) (cfg.x i) (cfg.C g i) (cfg.tail g i)) (hν2 : ν ≤ 1 / 2)
    (hK : 3 ≤ Scales.K g) (hd : Scales.d₀' g < κc.ρ / 8) (hρ1 : κc.ρ ≤ 1)
    {i j : ι} (hij : i ≠ j) (hs : sgap (cfg.pl g) i j ≤ 4 * Scales.d₀' g) {y : ℝ}
    (hy : y ∈ uIcc (Real.log (cfg.pl g i)) (Real.log (cfg.pl g j))) :
    HasDerivAt (cfg.Qsym hg hb hh hsv i j) (cfg.Qsym' hg hb hh hsv i j y) y ∧
      |cfg.Qsym hg hb hh hsv i j y - besselK0 (Real.exp y * dist (cfg.x i) (cfg.x j))| ≤
        Real.exp (-(c' / g)) * besselK0 (Real.exp y * dist (cfg.x i) (cfg.x j)) ∧
      |cfg.Qsym' hg hb hh hsv i j y + Real.exp y * dist (cfg.x i) (cfg.x j) *
          besselK1 (Real.exp y * dist (cfg.x i) (cfg.x j))| ≤
        Real.exp (-(c' / g)) * (besselK0 (Real.exp y * dist (cfg.x i) (cfg.x j)) +
          Real.exp y * dist (cfg.x i) (cfg.x j) *
            besselK1 (Real.exp y * dist (cfg.x i) (cfg.x j))) := by
  have hpi := Config.pl_pos hg hb hh i
  have hpj := Config.pl_pos hg hb hh j
  have hd0 := Scales.d₀'_pos hg
  have hlog : |Real.log (cfg.pl g i) - Real.log (cfg.pl g j)| < κc.ρ / 2 := by
    have : sgap (cfg.pl g) i j = |Real.log (cfg.pl g i) - Real.log (cfg.pl g j)| := by
      rw [sgap, Real.log_div hpi.ne' hpj.ne']
    linarith
  exact pair_coupling_asymp hPE ((hH i).mono_nu hν2 hg) ((hH j).mono_nu hν2 hg)
    (cfg.physVec hg hb hh hsv i) (cfg.physVec hg hb hh hsv j) hlog
    (cfg.one_le_min_pl_mul_dist hg hb hh hH hK (by linarith) hij hs) hpi hpj hy

end Config

/-! ### The coupling statement -/

/-- **The coupling of a pair** (lines 1716–1725, 1866–1870): `Q_ij(y)` is the coupling of the
pair of physical site vectors; `pairEntry_site` (applied with `ν = 1/2`, which the site
hypotheses with `ν ≤ 1/2` imply) gives the asymptotics on the segment between the log-poles. -/
theorem band_coupling_aux : CouplingStatement := by
  intro c β hc hβ κc hρ hρ1 hcξ hCξ
  obtain ⟨c', hc', hPE⟩ := pairEntry_site (C := κc.Cξ) hρ hρ1 hβ hcξ one_half_pos le_rfl
  refine ⟨c', hc', fun ν c₀ CZ hν hν2 hc₀ hCZ => ?_⟩
  have hd : ∀ᶠ g in 𝓝[>] (0 : ℝ), Scales.d₀' g < κc.ρ / 8 := by
    have ht := (Real.continuousAt_rpow_const 0 (30 / 1000 : ℝ) (Or.inr (by norm_num))).tendsto
    rw [Real.zero_rpow (by norm_num)] at ht
    exact (ht.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by positivity))
  filter_upwards [self_mem_nhdsWithin, hPE, Config.siteHyp c β ν c₀ hc, hd,
    Scales.tendsto_K.eventually_ge_atTop 3] with g (hg : 0 < g) hPEg hsh hdg hK
  intro ι _ cfg hb hh hsv
  have hd0 := Scales.d₀'_pos hg
  exact ⟨cfg.Qsym hg hb hh hsv, cfg.Qsym' hg hb hh hsv,
    fun n k l hkl x hx => cfg.Qm_eq_Qsym hg hb hh hsv (by linarith) n hkl hx,
    cfg.Qsym_comm hg hb hh hsv,
    fun i j hij hs y hy =>
      cfg.Qsym_asymp hg hb hh hsv hPEg (hsh ι cfg hb hh) hν2 hK hdg hρ1 hij hs hy⟩

end LTSmallExp.Comparison
