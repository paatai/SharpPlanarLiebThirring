import LTSmallExp.Comparison.Reduction.BandCoupling
import LTSmallExp.Comparison.Reduction.FreeResPot

/-!
# Section 9: the band matrices of active pairs at complex momentum

(paper, lines 1241, 1450, 1713–1725.) For `z` in the band-unit disks of two active sites and
`|Im z| < π/4` (so that `k = e^z` lies in the sector `|Im k| < Re k`), the free resolvent
`G(e^{2z})` acts by the Bessel kernel (`freeResC_sq_toL2CFun`). The entry `Q_kl(z)` of the band
matrix is then the entry of the pair of band-unit site vectors, and the active field `u_i(z)` is
the field of the band-unit site vector.

* `abs_im_exp_lt_re`: `|Im e^z| < Re e^z` for `|Im z| < π/4`.
* `SiteVector.memLp_src`, `SiteVector.conj_src`: the sources are square integrable and
  `conj f(z̄) = f(z)` on the disk.
* `two_pi_inner_freeResC_eq_pairEntry'`: `2π⟨f_i(z̄), G(e^{2z}) f_j(z)⟩` is the entry of the pair.
* `BandSites.Qm_eq_pairEntry'`, `BandSites.actField_eq`: the band matrix `Q` and the active
  fields at complex momentum.
* `norm_neutralCol_le`: the neutral column `√μ u − (∫u dμ)√μ` by duality against normalized
  neutral functions, for bounded densities.
* `BandSites.norm_Qm_le`, `BandSites.norm_nCol_le`: the entry bounds `|Q_kl(z)| ≤ CL(Re(e^z)D)`
  and `‖N_{ji}(z)‖ ≤ 2πe^{-c'/g}CL(Re(e^z)D)` of active pairs (lines 1713–1717), from
  `PairNormBounds` and `PairNeutralBounds`, the conclusions of `pairEntry_norm_le` and
  `pairEntry_neutral_le` at a fixed coupling.
-/

open MeasureTheory Set Metric Filter Topology
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace LTSmallExp.Comparison

/-- `k = e^z` lies in the sector `|Im k| < Re k` when `|Im z| < π/4`. -/
theorem abs_im_exp_lt_re {z : ℂ} (hz : |z.im| < Real.pi / 4) :
    |(Complex.exp z).im| < (Complex.exp z).re := by
  rw [Complex.exp_im, Complex.exp_re, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_lt_mul_of_pos_left ?_ (Real.exp_pos _)
  have hy := abs_lt.1 hz
  have h1 : 0 < Real.cos (z.im + Real.pi / 4) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hy.1, Real.pi_pos], by linarith [hy.2]⟩
  have h2 : 0 < Real.cos (z.im - Real.pi / 4) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hy.1], by linarith [hy.2, Real.pi_pos]⟩
  rw [Real.cos_add, Real.cos_pi_div_four, Real.sin_pi_div_four] at h1
  rw [Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four] at h2
  have hs : 0 < Real.sqrt 2 / 2 := by positivity
  rw [abs_lt]
  constructor <;> nlinarith

theorem exp_two_mul_eq_sq (z : ℂ) : Complex.exp (2 * z) = Complex.exp z ^ 2 := by
  rw [sq, ← Complex.exp_add, two_mul]

theorem conj_mem_siteDisk {Y : Plane → ℝ} {r : ℝ} {z : ℂ} (hz : z ∈ siteDisk Y r) :
    conj z ∈ siteDisk Y r := by
  rw [siteDisk, mem_ball] at hz ⊢
  rw [← Complex.conj_ofReal, Complex.dist_conj_conj]
  exact hz

namespace SiteVector

variable {g ρ c C : ℝ} {Y : Plane → ℝ}

/-- The source `f(z) = ξ(z) μ` of a site vector is square integrable on the disk if the density
is. -/
theorem memLp_src (sv : SiteVector g Y ρ c C) {z : ℂ} (hz : z ∈ siteDisk Y ρ)
    (hd : MemLp (dens Y) 2) : MemLp (sv.src z) 2 := by
  refine (hd.const_mul C).of_le ((sv.measurable z).aestronglyMeasurable.mul
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hd.aestronglyMeasurable))
    (Eventually.of_forall fun y => ?_)
  have hb := sv.bound z hz y
  have hC : 0 ≤ C := (norm_nonneg _).trans hb
  rw [src, norm_mul, Complex.norm_real, norm_mul, Real.norm_of_nonneg hC]
  exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

theorem conj_src (sv : SiteVector g Y ρ c C) {z : ℂ} (hz : z ∈ siteDisk Y ρ) (y : Plane) :
    conj (sv.src (conj z) y) = sv.src z y := by
  rw [src, src, map_mul, sv.conj_eq z hz y, Complex.conj_conj, Complex.conj_ofReal]

/-- A site vector of `Y` as a site vector of a well `Y'` equal to `Y`. -/
def ofEq (sv : SiteVector g Y ρ c C) {Y' : Plane → ℝ} (h : Y = Y') : SiteVector g Y' ρ c C :=
  h ▸ sv

theorem field_ofEq (sv : SiteVector g Y ρ c C) {Y' : Plane → ℝ} (h : Y = Y') (z : ℂ) :
    (sv.ofEq h).field z = sv.field z := by
  subst h
  rfl

end SiteVector

theorem pairEntry_ofEq {g ρ c C ρ' c' C' : ℝ} {Yi Yj Yi' Yj' : Plane → ℝ}
    (svi : SiteVector g Yi ρ c C) (svj : SiteVector g Yj ρ' c' C') (hi : Yi = Yi') (hj : Yj = Yj')
    (z : ℂ) : pairEntry (svi.ofEq hi) (svj.ofEq hj) z = pairEntry svi svj z := by
  subst hi
  subst hj
  rfl

/-- The conclusion of `pairEntry_neutral_le` at the coupling `g`. -/
def PairNeutralBounds (g ν β c' : ℝ) : Prop :=
  ∀ (ρ c C ti tj : ℝ) (xi xj : Plane) (Cci σi Ccj σj : Plane → ℝ),
    SiteHyp g ν β ti xi Cci σi → SiteHyp g ν β tj xj Ccj σj →
    ∀ svi : SiteVector g (Cci + σi) ρ c C,
    0 < ρ → ρ ≤ 1 → |Real.log ti| ≤ 1 → 5 ≤ dist xi xj →
    ∀ z ∈ siteDisk (Cci + σi) (ρ / 2), z ∈ siteDisk (Ccj + σj) (ρ / 2) →
    ∀ h : Plane → ℂ, Measurable h → IsNeutral (Ccj + σj) h →
      Integrable (fun y => ‖h y‖ ^ 2) (siteMeasure (Ccj + σj)) →
      ∫ y, ‖h y‖ ^ 2 ∂siteMeasure (Ccj + σj) ≤ 1 →
      ‖∫ y, h y * svi.field z y ∂siteMeasure (Ccj + σj)‖ ≤
        Real.exp (-(c' / g)) * C * Lfun ((Complex.exp z).re * dist xi xj)

section Neutral

/-- **The variance by duality** (lines 1715–1717): if `u = v` `μ`-a.e. and every normalized
neutral `h` has `|∫ h v dμ| ≤ B`, then `∫|u − ∫u dμ|² dμ ≤ B²`. -/
theorem integral_norm_sub_mean_sq_le {μ : Measure Plane} [IsProbabilityMeasure μ]
    {u v : Plane → ℂ} (hum : Measurable u) (huv : u =ᵐ[μ] v)
    (hi : Integrable (fun y => ‖u y - ∫ y', u y' ∂μ‖ ^ 2) μ) {B : ℝ}
    (hB : ∀ h : Plane → ℂ, Measurable h → ∫ y, h y ∂μ = 0 →
      Integrable (fun y => ‖h y‖ ^ 2) μ → ∫ y, ‖h y‖ ^ 2 ∂μ ≤ 1 → ‖∫ y, h y * v y ∂μ‖ ≤ B) :
    ∫ y, ‖u y - ∫ y', u y' ∂μ‖ ^ 2 ∂μ ≤ B ^ 2 := by
  have hB0 : 0 ≤ B := by
    have h0 := hB 0 measurable_const (by simp) (by simp) (by simp)
    simpa using h0
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ y', u y' ∂μ := ⟨_, rfl⟩
  rw [← hm] at hi ⊢
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ y, ‖u y - m‖ ^ 2 ∂μ := ⟨_, rfl⟩
  rw [← hI]
  have hI0 : 0 ≤ I := hI ▸ integral_nonneg fun y => sq_nonneg _
  rcases hI0.eq_or_lt with hI00 | hIpos
  · rw [← hI00]; positivity
  have hsubm : Measurable fun y => u y - m := hum.sub_const m
  have hL2 : MemLp (fun y => u y - m) 2 μ :=
    (memLp_two_iff_integrable_sq_norm hsubm.aestronglyMeasurable).2 hi
  have hL1 : Integrable (fun y => u y - m) μ := hL2.integrable one_le_two
  have hu1 : Integrable u μ :=
    (hL1.add (integrable_const m)).congr (Eventually.of_forall fun y => by simp)
  have hmean : ∫ y, (u y - m) ∂μ = 0 := by
    rw [integral_sub hu1 (integrable_const m), integral_const, ← hm]
    simp
  obtain ⟨N, hN⟩ : ∃ N, N = Real.sqrt I := ⟨_, rfl⟩
  have hNpos : 0 < N := hN ▸ Real.sqrt_pos.2 hIpos
  have hNI : N ^ 2 = I := by rw [hN, Real.sq_sqrt hI0]
  have hNc : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hNpos.ne'
  have hnorm : ∀ y, ‖conj (u y - m) / (N : ℂ)‖ ^ 2 = ‖u y - m‖ ^ 2 / N ^ 2 := fun y => by
    rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hNpos.le, div_pow]
  have hint : Integrable (fun y => ‖conj (u y - m) / (N : ℂ)‖ ^ 2) μ := by
    simp_rw [hnorm]
    exact hi.div_const _
  have hneu : ∫ y, conj (u y - m) / (N : ℂ) ∂μ = 0 := by
    rw [integral_div, integral_conj, hmean, map_zero, zero_div]
  have hone : ∫ y, ‖conj (u y - m) / (N : ℂ)‖ ^ 2 ∂μ ≤ 1 := by
    simp_rw [hnorm]
    rw [integral_div, ← hI, hNI, div_self hIpos.ne']
  have key := hB (fun y => conj (u y - m) / (N : ℂ))
    ((Complex.continuous_conj.measurable.comp hsubm).div_const _) hneu hint hone
  have hsq : Integrable (fun y => ((‖u y - m‖ ^ 2 : ℝ) : ℂ)) μ := hi.ofReal
  have hcm : Integrable (fun y => conj (u y - m) * m) μ := by
    refine (hL1.norm.mul_const ‖m‖).mono'
      ((Complex.continuous_conj.measurable.comp hsubm).mul_const m).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [norm_mul, Complex.norm_conj]
  have hval : ∫ y, conj (u y - m) / (N : ℂ) * v y ∂μ = (N : ℂ) := by
    have e1 : ∫ y, conj (u y - m) / (N : ℂ) * v y ∂μ =
        ∫ y, (((‖u y - m‖ ^ 2 : ℝ) : ℂ) + conj (u y - m) * m) / (N : ℂ) ∂μ := by
      refine integral_congr_ae (huv.mono fun y hy => ?_)
      dsimp only
      rw [← hy, div_mul_eq_mul_div]
      congr 1
      have hc : conj (u y - m) * (u y - m) = ((‖u y - m‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.conj_mul']; push_cast; ring
      linear_combination hc
    rw [e1, integral_div, integral_add hsq hcm, integral_mul_const, integral_conj, hmean,
      map_zero, zero_mul, add_zero, integral_complex_ofReal, ← hI, ← hNI]
    field_simp
    push_cast
    ring
  rw [hval, Complex.norm_real, Real.norm_of_nonneg hNpos.le] at key
  rw [← hNI]
  exact pow_le_pow_left₀ hNpos.le key 2

theorem isProbabilityMeasure_siteMeasure_of_dens {W : Plane → ℝ} (hd0 : ∀ y, 0 ≤ dens W y)
    (hdi : Integrable (dens W)) (hint : ∫ y, dens W y = 1) :
    IsProbabilityMeasure (siteMeasure W) := by
  constructor
  rw [siteMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hdi (Eventually.of_forall hd0), hint, ENNReal.ofReal_one]

theorem memLp_two_of_le {f : Plane → ℝ} (hfm : Measurable f) (hf0 : ∀ y, 0 ≤ f y)
    (hfi : Integrable f) {b : ℝ} (hb : ∀ y, f y ≤ b) : MemLp f 2 := by
  refine (memLp_two_iff_integrable_sq_norm hfm.aestronglyMeasurable).2
    ((hfi.const_mul b).mono' (hfm.norm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_))
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (hf0 y), abs_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right (hb y) (hf0 y)

/-- **The neutral column** (lines 1715–1717): if `μ_W` is a bounded probability density and every
normalized neutral `h` has `|∫ h v dμ_W| ≤ B`, then `‖√μ_W u − (∫u dμ_W)√μ_W‖ ≤ B` for the class
`u` of `v ∈ L²`. -/
theorem norm_neutralCol_le {W : Plane → ℝ} (hWm : Measurable (dens W))
    (hd0 : ∀ y, 0 ≤ dens W y) (hdi : Integrable (dens W)) (hint : ∫ y, dens W y = 1) {b : ℝ}
    (hb : ∀ y, dens W y ≤ b) {v : Plane → ℂ} (hv : MemLp v 2) {B : ℝ}
    (hB : ∀ h : Plane → ℂ, Measurable h → IsNeutral W h →
      Integrable (fun y => ‖h y‖ ^ 2) (siteMeasure W) → ∫ y, ‖h y‖ ^ 2 ∂siteMeasure W ≤ 1 →
        ‖∫ y, h y * v y ∂siteMeasure W‖ ≤ B) :
    ‖sqrtMulC (dens W) (toL2CFun v) - siteMeanC W (toL2CFun v) • sqrtDensC W‖ ≤ B := by
  have := isProbabilityMeasure_siteMeasure_of_dens hd0 hdi hint
  have hB0 : 0 ≤ B := by
    have h0 := hB 0 measurable_const (by simp [IsNeutral]) (by simp) (by simp)
    simpa using h0
  have hsm : Measurable fun y => ((Real.sqrt (dens W y) : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp hWm.sqrt
  have hsb : ∀ y, ‖((Real.sqrt (dens W y) : ℝ) : ℂ)‖ ≤ Real.sqrt b := fun y => by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (hb y)
  have hss : ∀ y, ‖((Real.sqrt (dens W y) : ℝ) : ℂ)‖ ^ 2 = dens W y := fun y => by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hd0 y)]
  have hsL : MemLp (fun y => ((Real.sqrt (dens W y) : ℝ) : ℂ)) 2 :=
    (memLp_two_iff_integrable_sq_norm hsm.aestronglyMeasurable).2
      (hdi.congr (Eventually.of_forall fun y => (hss y).symm))
  have hum : Measurable (toL2CFun v : Plane → ℂ) := (Lp.stronglyMeasurable _).measurable
  have hw : ((sqrtMulC (dens W) (toL2CFun v) - siteMeanC W (toL2CFun v) • sqrtDensC W :
      LTFixedRank.L2C) :
      Plane → ℂ) =ᵐ[volume] fun y => ((Real.sqrt (dens W y) : ℝ) : ℂ) *
        ((toL2CFun v : Plane → ℂ) y - siteMeanC W (toL2CFun v)) := by
    filter_upwards [Lp.coeFn_sub (sqrtMulC (dens W) (toL2CFun v))
        (siteMeanC W (toL2CFun v) • sqrtDensC W), coeFn_mulL2C hsm hsb (toL2CFun v),
      Lp.coeFn_smul (siteMeanC W (toL2CFun v)) (sqrtDensC W), coeFn_toL2CFun hsL]
      with y h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h3, Pi.smul_apply, smul_eq_mul]
    change (mulL2C (fun y => ((Real.sqrt (dens W y) : ℝ) : ℂ)) (toL2CFun v) : Plane → ℂ) y -
      siteMeanC W (toL2CFun v) * (toL2CFun (fun y => ((Real.sqrt (dens W y) : ℝ) : ℂ)) :
        Plane → ℂ) y = _
    rw [h2, h4]
    ring
  have hpt : ∀ y, ‖((Real.sqrt (dens W y) : ℝ) : ℂ) *
      ((toL2CFun v : Plane → ℂ) y - siteMeanC W (toL2CFun v))‖ ^ 2 =
      dens W y * ‖(toL2CFun v : Plane → ℂ) y - siteMeanC W (toL2CFun v)‖ ^ 2 := fun y => by
    rw [norm_mul, mul_pow, hss]
  have hsq := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable
    (sqrtMulC (dens W) (toL2CFun v) - siteMeanC W (toL2CFun v) • sqrtDensC W))).1 (Lp.memLp _)
  have hdi2 : Integrable fun y =>
      dens W y * ‖(toL2CFun v : Plane → ℂ) y - siteMeanC W (toL2CFun v)‖ ^ 2 :=
    hsq.congr (hw.mono fun y hy => by dsimp only at hy ⊢; rw [hy, hpt])
  have hnsq : ‖sqrtMulC (dens W) (toL2CFun v) - siteMeanC W (toL2CFun v) • sqrtDensC W‖ ^ 2 =
      ∫ y, ‖(toL2CFun v : Plane → ℂ) y - siteMeanC W (toL2CFun v)‖ ^ 2 ∂siteMeasure W := by
    rw [L2_norm_sq_eq_integral, PairEntry.integral_siteMeasure_real hWm hd0]
    exact integral_congr_ae (hw.mono fun y hy => by dsimp only at hy ⊢; rw [hy, hpt])
  have hi : Integrable (fun y => ‖(toL2CFun v : Plane → ℂ) y -
      ∫ y', (toL2CFun v : Plane → ℂ) y' ∂siteMeasure W‖ ^ 2) (siteMeasure W) := by
    have hm' : Measurable fun y => (dens W y).toNNReal := hWm.real_toNNReal
    have e := integrable_withDensity_iff_integrable_smul hm' (μ := volume)
      (g := fun y => ‖(toL2CFun v : Plane → ℂ) y - siteMeanC W (toL2CFun v)‖ ^ 2)
    simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hd0 _)] at e
    exact e.2 hdi2
  have hvar := integral_norm_sub_mean_sq_le (μ := siteMeasure W) hum
    ((withDensity_absolutelyContinuous _ _).ae_le (coeFn_toL2CFun hv)) hi hB
  change ∫ y, ‖(toL2CFun v : Plane → ℂ) y - siteMeanC W (toL2CFun v)‖ ^ 2 ∂siteMeasure W ≤
    B ^ 2 at hvar
  rw [← hnsq] at hvar
  nlinarith [norm_nonneg (sqrtMulC (dens W) (toL2CFun v) -
    siteMeanC W (toL2CFun v) • sqrtDensC W)]

end Neutral

/-- The conclusion of `pairEntry_norm_le` at the coupling `g`. -/
def PairNormBounds (g ν β : ℝ) : Prop :=
  ∀ (ρ c C ti tj : ℝ) (xi xj : Plane) (Cci σi Ccj σj : Plane → ℝ),
    SiteHyp g ν β ti xi Cci σi → SiteHyp g ν β tj xj Ccj σj →
    ∀ (svi : SiteVector g (Cci + σi) ρ c C) (svj : SiteVector g (Ccj + σj) ρ c C),
    0 < ρ → ρ ≤ 1 → |Real.log ti| ≤ 1 → 5 ≤ dist xi xj →
    ∀ z ∈ siteDisk (Cci + σi) (ρ / 2), z ∈ siteDisk (Ccj + σj) (ρ / 2) →
      ‖pairEntry svi svj z‖ ≤ 6 * C ^ 2 * Lfun ((Complex.exp z).re * dist xi xj)

section Pair

variable {g ρ c C ρ' c' C' : ℝ} {Yi Yj : Plane → ℝ}

/-- **`2π⟨f_i(z̄), G(e^{2z}) f_j(z)⟩` is the entry of the pair** (lines 1241, 1713) for `z` in
both disks with `|Im z| < π/4`. -/
theorem two_pi_inner_freeResC_eq_pairEntry' (svi : SiteVector g Yi ρ c C)
    (svj : SiteVector g Yj ρ' c' C') {z : ℂ} (hi : z ∈ siteDisk Yi ρ) (hj : z ∈ siteDisk Yj ρ')
    (hz : |z.im| < Real.pi / 4) (hdi : MemLp (dens Yi) 2) (hdj : MemLp (dens Yj) 2) :
    ((2 * Real.pi : ℝ) : ℂ) * ⟪toL2CFun (svi.src (conj z)),
      freeResC (Complex.exp (2 * z)) (toL2CFun (svj.src z))⟫_ℂ = pairEntry svi svj z := by
  have hsec := abs_im_exp_lt_re hz
  have hsj := svj.memLp_src hj hdj
  have hsi := svi.memLp_src (conj_mem_siteDisk hi) hdi
  have hpot := FreeResPot.memLp_potC (FreeResPot.re_pos_of_mem_sector hsec) hsj
  rw [exp_two_mul_eq_sq, freeResC_sq_toL2CFun hsec hsj, FreeResPot.inner_toL2CFun hpot,
    pairEntry, pairC]
  push_cast
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toL2CFun hsi] with y hy
  rw [hy, svi.conj_src hi]

end Pair

namespace BandSites

variable {ι : Type*} [Fintype ι] (S : BandSites ι) {κc : BandConsts}

omit [Fintype ι] in
/-- **The band entries at complex momentum** (lines 1241, 1450, 1713): for `k ≠ l` and `z` in the
band-unit disks of both sites with `|Im z| < π/4`, `Q_kl(z)` is the entry of the pair of
band-unit site vectors. -/
theorem Qm_eq_pairEntry' (h : S.VecHyp κc) {k l : Fin S.nAct} (hkl : k ≠ l) {z : ℂ}
    (hk : z ∈ siteDisk (S.bs (S.Y (S.site k))) κc.ρ)
    (hl : z ∈ siteDisk (S.bs (S.Y (S.site l))) κc.ρ) (hz : |z.im| < Real.pi / 4)
    (hdk : MemLp (dens (S.bs (S.Y (S.site k)))) 2)
    (hdl : MemLp (dens (S.bs (S.Y (S.site l)))) 2) :
    S.Qm κc z k l = pairEntry (S.bandVec h (S.site k)) (S.bandVec h (S.site l)) z := by
  rw [Qm, Matrix.of_apply, ite_eq_right hkl, S.actSrc_eq h, S.actSrc_eq h,
    two_pi_inner_freeResC_eq_pairEntry' _ _ hk hl hz hdk hdl]

omit [Fintype ι] in
/-- The active field `u_i(z) = G(e^{2z}) f_i(z)` is the field of the band-unit site vector. -/
theorem actField_eq (h : S.VecHyp κc) {i : ι} {z : ℂ} (hi : z ∈ siteDisk (S.bs (S.Y i)) κc.ρ)
    (hz : |z.im| < Real.pi / 4) (hd : MemLp (dens (S.bs (S.Y i))) 2) :
    S.actField κc i z = toL2CFun ((S.bandVec h i).field z) := by
  rw [actField, S.actSrc_eq h, exp_two_mul_eq_sq,
    freeResC_sq_toL2CFun (abs_im_exp_lt_re hz) ((S.bandVec h i).memLp_src hi hd)]
  rfl

omit [Fintype ι] in
/-- The band-unit well of a site is the sum of the band-unit core and tail. -/
theorem bs_Y_eq (i : ι) :
    S.bs (S.Y i) = LTFixedRank.rescale S.κ 0 (S.C i) + LTFixedRank.rescale S.κ 0 (S.σ i) := by
  rw [S.bs_eq_rescale, Y, OneSiteBasic.rescale_add]

omit [Fintype ι] in
/-- **The entries of a pair of band-unit site vectors** (lines 1713–1714, `pairEntry_norm_le` in
band units): `|Q_ij(z)| ≤ 6C²L(Re(e^z) D_ij)`, `D_ij = κ|x_i − x_j|`, when `|log(t_i/κ)| ≤ 1`,
`D_ij ≥ 5` and `z` lies in the half disks of both sites. -/
theorem norm_pairEntry_bandVec_le {ν β : ℝ} (hPN : PairNormBounds S.g ν β) (h : S.VecHyp κc)
    (hH : ∀ i, SiteHyp S.g ν β (S.t i) (S.x i) (S.C i) (S.σ i)) (hρ : 0 < κc.ρ)
    (hρ1 : κc.ρ ≤ 1) {i j : ι} (hti : |Real.log (S.t i / S.κ)| ≤ 1)
    (hD : 5 ≤ S.κ * dist (S.x i) (S.x j)) {z : ℂ}
    (hzi : z ∈ siteDisk (S.bs (S.Y i)) (κc.ρ / 2)) (hzj : z ∈ siteDisk (S.bs (S.Y j)) (κc.ρ / 2)) :
    ‖pairEntry (S.bandVec h i) (S.bandVec h j) z‖ ≤
      6 * κc.Cξ ^ 2 * Lfun ((Complex.exp z).re * (S.κ * dist (S.x i) (S.x j))) := by
  have hdist : dist (S.κ • S.x i) (S.κ • S.x j) = S.κ * dist (S.x i) (S.x j) := by
    rw [dist_smul₀, Real.norm_of_nonneg h.κ_pos.le]
  have key := hPN κc.ρ κc.cξ κc.Cξ (S.t i / S.κ) (S.t j / S.κ) (S.κ • S.x i) (S.κ • S.x j) _ _ _ _
    ((hH i).rescale_origin h.κ_pos) ((hH j).rescale_origin h.κ_pos)
    ((S.bandVec h i).ofEq (S.bs_Y_eq i)) ((S.bandVec h j).ofEq (S.bs_Y_eq j)) hρ hρ1 hti
    (by rw [hdist]; exact hD) z (by rw [← S.bs_Y_eq i]; exact hzi)
    (by rw [← S.bs_Y_eq j]; exact hzj)
  rwa [pairEntry_ofEq, hdist] at key

omit [Fintype ι] in
/-- **The entries of `Q` at complex momentum** (lines 1713–1714): for active `k ≠ l`,
`|Q_kl(z)| ≤ 6C²L(Re(e^z) D_kl)`. -/
theorem norm_Qm_le {ν β : ℝ} (hPN : PairNormBounds S.g ν β) (h : S.VecHyp κc)
    (hH : ∀ i, SiteHyp S.g ν β (S.t i) (S.x i) (S.C i) (S.σ i)) (hρ : 0 < κc.ρ)
    (hρ1 : κc.ρ ≤ 1) (hdens : ∀ i, MemLp (dens (S.bs (S.Y i))) 2) {k l : Fin S.nAct}
    (hkl : k ≠ l) (htk : |Real.log (S.t (S.site k) / S.κ)| ≤ 1)
    (hD : 5 ≤ S.κ * dist (S.x (S.site k)) (S.x (S.site l))) {z : ℂ}
    (hzk : z ∈ siteDisk (S.bs (S.Y (S.site k))) (κc.ρ / 2))
    (hzl : z ∈ siteDisk (S.bs (S.Y (S.site l))) (κc.ρ / 2)) (hz : |z.im| < Real.pi / 4) :
    ‖S.Qm κc z k l‖ ≤
      6 * κc.Cξ ^ 2 * Lfun ((Complex.exp z).re * (S.κ * dist (S.x (S.site k)) (S.x (S.site l)))) := by
  have hsub : ∀ m, siteDisk (S.bs (S.Y m)) (κc.ρ / 2) ⊆ siteDisk (S.bs (S.Y m)) κc.ρ := fun m =>
    ball_subset_ball (half_le_self hρ.le)
  rw [S.Qm_eq_pairEntry' h hkl (hsub _ hzk) (hsub _ hzl) hz (hdens _) (hdens _)]
  exact S.norm_pairEntry_bandVec_le hPN h hH hρ hρ1 htk hD hzk hzl

omit [Fintype ι] in
/-- **The neutral columns at complex momentum** (lines 1713–1717, `pairEntry_neutral_le` in band
units): `‖N_{ji}(z)‖ ≤ 2π e^{-c'/g} C L(Re(e^z) D_ij)` when the band densities are bounded,
`|log(t_i/κ)| ≤ 1`, `D_ij ≥ 5` and `z` lies in the half disks of both sites. -/
theorem norm_nCol_le {ν β c' : ℝ} (hPN : PairNeutralBounds S.g ν β c') (h : S.VecHyp κc)
    (hH : ∀ i, SiteHyp S.g ν β (S.t i) (S.x i) (S.C i) (S.σ i)) (hρ : 0 < κc.ρ)
    (hρ1 : κc.ρ ≤ 1)
    (hSD : ∀ i, PairEntry.SiteDens S.g β (S.t i / S.κ) (S.κ • S.x i) (S.bs (S.Y i)))
    (hbdd : ∀ i, ∃ b, ∀ y, dens (S.bs (S.Y i)) y ≤ b) {i j : ι}
    (hti : |Real.log (S.t i / S.κ)| ≤ 1) (hD : 5 ≤ S.κ * dist (S.x i) (S.x j)) {z : ℂ}
    (hzi : z ∈ siteDisk (S.bs (S.Y i)) (κc.ρ / 2)) (hzj : z ∈ siteDisk (S.bs (S.Y j)) (κc.ρ / 2))
    (hz : |z.im| < Real.pi / 4) :
    ‖S.nCol κc j i z‖ ≤ 2 * Real.pi * (Real.exp (-(c' / S.g)) * κc.Cξ *
      Lfun ((Complex.exp z).re * (S.κ * dist (S.x i) (S.x j)))) := by
  have hji : j ≠ i := by
    rintro rfl
    rw [dist_self, mul_zero] at hD
    norm_num at hD
  have hdist : dist (S.κ • S.x i) (S.κ • S.x j) = S.κ * dist (S.x i) (S.x j) := by
    rw [dist_smul₀, Real.norm_of_nonneg h.κ_pos.le]
  have hdens : ∀ m, MemLp (dens (S.bs (S.Y m))) 2 := fun m =>
    memLp_two_of_le (hSD m).measurable (hSD m).nonneg (hSD m).integrable (hbdd m).choose_spec
  have hzi' : z ∈ siteDisk (S.bs (S.Y i)) κc.ρ := ball_subset_ball (half_le_self hρ.le) hzi
  have hv : MemLp ((S.bandVec h i).field z) 2 :=
    FreeResPot.memLp_potC (FreeResPot.re_pos_of_mem_sector (abs_im_exp_lt_re hz))
      ((S.bandVec h i).memLp_src hzi' (hdens i))
  rw [nCol, ite_eq_right hji, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    S.actField_eq h hzi' hz (hdens i)]
  refine mul_le_mul_of_nonneg_left (norm_neutralCol_le (hSD j).measurable (hSD j).nonneg
    (hSD j).integrable (hSD j).integral_eq (hbdd j).choose_spec hv ?_) (by positivity)
  intro hf hfm hneu hint h1
  rw [S.bs_Y_eq j] at hneu hint h1 hzj ⊢
  have key := hPN κc.ρ κc.cξ κc.Cξ (S.t i / S.κ) (S.t j / S.κ) (S.κ • S.x i) (S.κ • S.x j) _ _ _ _
    ((hH i).rescale_origin h.κ_pos) ((hH j).rescale_origin h.κ_pos)
    ((S.bandVec h i).ofEq (S.bs_Y_eq i)) hρ hρ1 hti (by rw [hdist]; exact hD) z
    (by rw [← S.bs_Y_eq i]; exact hzi) hzj hf hfm hneu hint h1
  rwa [SiteVector.field_ofEq, hdist] at key

end BandSites

end LTSmallExp.Comparison
