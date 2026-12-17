import LTSmallExp.Comparison.Cubes.GradBridge
import LTSmallExp.Comparison.Reduction.BandCoupling

/-!
# Local `L^{2+g}` bounds for the gradients of the active fields

For a site in units with `|log t| ≤ 1` and a bounded coordinate `ξ(z)`, the local bound of the
field (paper, (F2) at lines 1245–1246, `OneSiteSobolev.field_sobolev_le_aux`) controls on every
unit square `Q` the integral `∫_Q |∇ G(e^{2z}) (ξ(z) μ)|^{2+g}` by
`(C g^{−C} L((Re e^z) dist(x, Q)))^{2+g}`. The field bound is stated for the pointwise gradient of
the potential; for a bounded source this is the Fourier gradient (`freeGradC_exp_ae_eq_fderiv`).
A general source `f ∈ L²` is the limit in `L²` of its truncations `f 1_{|f| ≤ N}`, and Fatou's lemma
along an almost everywhere convergent subsequence passes the bound to the limit
(`lintegral_freeGradC_rpow_le`).

* `truncFn`, `tendsto_toLp_truncFn`: truncations and their convergence in `L²`.
* `lintegral_freeGradC_rpow_le`: bounds for the truncations pass to the source.
* `lintegral_fderiv_rpow_le_of_integral`: for bounded sources the real integral bound of the
  field estimate gives the bound in `[0, ∞]`.
* `lintegral_freeGradC_src_le`: the local bound for a site in units with `|log t| ≤ 1`.
* `BandSites.lintegral_gradCol_le`: the local bound for the gradient columns of a band.
-/

open MeasureTheory Metric Filter Topology Set ComplexConjugate
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

namespace LTSmallExp.Comparison.Cubes

open LTFixedRank (L2C rescale)
open OneSiteKernel
open OneSiteBasic (sector)

/-! ### Truncations -/

/-- The truncation `f 1_{|f| ≤ N}` of `f` at height `N`. -/
def truncFn (N : ℝ) (f : Plane → ℂ) (y : Plane) : ℂ := if ‖f y‖ ≤ N then f y else 0

theorem norm_truncFn_le (N : ℝ) (f : Plane → ℂ) (y : Plane) : ‖truncFn N f y‖ ≤ ‖f y‖ := by
  unfold truncFn
  split_ifs <;> simp

theorem norm_truncFn_le_bound {N : ℝ} (hN : 0 ≤ N) (f : Plane → ℂ) (y : Plane) :
    ‖truncFn N f y‖ ≤ N := by
  unfold truncFn
  split_ifs with h
  · exact h
  · simpa using hN

theorem measurable_truncFn {f : Plane → ℂ} (hf : Measurable f) (N : ℝ) :
    Measurable (truncFn N f) :=
  Measurable.ite (measurableSet_le hf.norm measurable_const) hf measurable_const

theorem memLp_truncFn {f : Plane → ℂ} (hf : Measurable f) (hf2 : MemLp f 2) (N : ℝ) :
    MemLp (truncFn N f) 2 :=
  hf2.mono (measurable_truncFn hf N).aestronglyMeasurable
    (Eventually.of_forall fun y => norm_truncFn_le N f y)

theorem norm_truncFn_sub_le (N : ℝ) (f : Plane → ℂ) (y : Plane) :
    ‖truncFn N f y - f y‖ ≤ ‖f y‖ := by
  unfold truncFn
  split_ifs <;> simp

theorem truncFn_eq_of_le {N : ℝ} {f : Plane → ℂ} {y : Plane} (h : ‖f y‖ ≤ N) :
    truncFn N f y = f y := by
  simp [truncFn, h]

/-- The truncations converge to `f` in `L²`. -/
theorem tendsto_toLp_truncFn {f : Plane → ℂ} (hf : Measurable f) (hf2 : MemLp f 2) :
    Tendsto (fun N : ℕ => (memLp_truncFn hf hf2 N).toLp (truncFn N f)) atTop
      (𝓝 (hf2.toLp f)) := by
  refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun N : ℕ => truncFn N f)
    (fun N => memLp_truncFn hf hf2 N) f hf2).2 ?_
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hrw : ∀ N : ℕ, eLpNorm (truncFn N f - f) 2 volume =
      (∫⁻ y, ‖truncFn N f y - f y‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
    intro N
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      ((measurable_truncFn hf N).sub hf).aestronglyMeasurable, h2]
    rfl
  simp_rw [hrw]
  have hfin : ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ≠ ∞ := by
    have := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (μ := volume) two_ne_zero
      ENNReal.ofNat_ne_top hf2.eLpNorm_lt_top
    rw [h2] at this
    exact this.ne
  have hlim : Tendsto (fun N : ℕ => ∫⁻ y, ‖truncFn N f y - f y‖ₑ ^ (2 : ℝ)) atTop
      (𝓝 (∫⁻ _ : Plane, (0 : ℝ≥0∞))) := by
    refine tendsto_lintegral_of_dominated_convergence (fun y => ‖f y‖ₑ ^ (2 : ℝ))
      (fun N => (((measurable_truncFn hf N).sub hf).eNorm).pow_const _) (fun N => ?_) hfin ?_
    · refine Eventually.of_forall fun y => ?_
      dsimp only
      gcongr
      exact eNorm_le_iff_norm_le.2 ((norm_truncFn_sub_le N f y).trans (le_of_eq rfl))
    · refine Eventually.of_forall fun y => ?_
      obtain ⟨N₀, hN₀⟩ := exists_nat_ge ‖f y‖
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N₀] with N hN
      have hle : ‖f y‖ ≤ (N : ℝ) := hN₀.trans (by exact_mod_cast hN)
      rw [truncFn_eq_of_le hle, sub_self, eNorm_zero,
        ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [lintegral_zero] at hlim
  have hc := ((ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).tendsto 0).comp hlim
  rwa [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hc

/-- **Bounds for the truncations pass to the source**: if the gradients of the potentials of all
truncations of `f ∈ L²` satisfy `∫_s |∇u_N|^q ≤ B`, then `∫_s |∂_m G(e^{2z}) f|^q ≤ B`. -/
theorem lintegral_freeGradC_rpow_le {z : ℂ} (hz : |z.im| ≤ 7 / 10) {f : Plane → ℂ}
    (hfm : Measurable f) (hf2 : MemLp f 2) {s : Set Plane} {q : ℝ} (hq : 0 < q) {B : ℝ≥0∞}
    (hB : ∀ N : ℕ, ∫⁻ y in s, ‖fderiv ℝ (potC (Complex.exp z) (truncFn N f)) y‖ₑ ^ q ≤ B)
    (m : Fin 2) :
    ∫⁻ y in s, ‖(freeGradC m (Complex.exp (2 * z)) (hf2.toLp f) : Plane → ℂ) y‖ₑ ^ q ≤ B := by
  set F : ℕ → L2C := fun N =>
    freeGradC m (Complex.exp (2 * z)) ((memLp_truncFn hfm hf2 N).toLp (truncFn N f)) with hF
  have hlim : Tendsto F atTop (𝓝 (freeGradC m (Complex.exp (2 * z)) (hf2.toLp f))) :=
    ((freeGradC m (Complex.exp (2 * z))).continuous.tendsto _).comp
      (tendsto_toLp_truncFn hfm hf2)
  obtain ⟨ns, -, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hFN : ∀ N : ℕ, ∫⁻ y in s, ‖(F N : Plane → ℂ) y‖ₑ ^ q ≤ B := by
    intro N
    have hNb : ∀ y, ‖truncFn N f y‖ ≤ ((N : ℝ≥0) : ℝ) := fun y => by
      rw [NNReal.coe_natCast]; exact norm_truncFn_le_bound (Nat.cast_nonneg N) f y
    have hbr := freeGradC_exp_ae_eq_fderiv hz (measurable_truncFn hfm N) hNb
      (memLp_truncFn hfm hf2 N) m
    calc ∫⁻ y in s, ‖(F N : Plane → ℂ) y‖ₑ ^ q
        = ∫⁻ y in s, ‖fderiv ℝ (potC (Complex.exp z) (truncFn N f)) y
            (EuclideanSpace.single m 1)‖ₑ ^ q := by
          refine lintegral_congr_ae (ae_restrict_of_ae ?_)
          filter_upwards [hbr] with y hy
          rw [hF]
          dsimp only
          rw [hy]
      _ ≤ ∫⁻ y in s, ‖fderiv ℝ (potC (Complex.exp z) (truncFn N f)) y‖ₑ ^ q := by
          refine lintegral_mono fun y => ENNReal.rpow_le_rpow ?_ hq.le
          refine eNorm_le_iff_norm_le.2 ?_
          refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
          simp
      _ ≤ B := hB N
  have hpt : ∀ᵐ y ∂(volume.restrict s),
      ‖(freeGradC m (Complex.exp (2 * z)) (hf2.toLp f) : Plane → ℂ) y‖ₑ ^ q =
        liminf (fun j => ‖(F (ns j) : Plane → ℂ) y‖ₑ ^ q) atTop := by
    refine ae_restrict_of_ae ?_
    filter_upwards [hae] with y hy
    have h1 := ((ENNReal.continuous_rpow_const (y := q)).tendsto _).comp
      ((continuous_eNorm.tendsto _).comp hy)
    exact h1.liminf_eq.symm
  calc ∫⁻ y in s, ‖(freeGradC m (Complex.exp (2 * z)) (hf2.toLp f) : Plane → ℂ) y‖ₑ ^ q
      = ∫⁻ y in s, liminf (fun j => ‖(F (ns j) : Plane → ℂ) y‖ₑ ^ q) atTop :=
        lintegral_congr_ae hpt
    _ ≤ liminf (fun j => ∫⁻ y in s, ‖(F (ns j) : Plane → ℂ) y‖ₑ ^ q) atTop :=
        lintegral_liminf_le' fun j =>
          ((Lp.aestronglyMeasurable (F (ns j))).restrict.eNorm).pow_const q
    _ ≤ liminf (fun _ : ℕ => B) atTop :=
        liminf_le_liminf (Eventually.of_forall fun j => hFN (ns j))
    _ = B := liminf_const B

/-! ### Bounded sources -/

theorem integrable_ker0 {k : ℂ} (hk : 0 < k.re) : Integrable (ker0 k) := by
  refine ⟨(measurable_ker0 k).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (ker0_nonneg k))]
  exact lintegral_ker0_lt_top hk

/-- The potential of a bounded source is bounded. -/
theorem norm_potC_le_of_bound {k : ℂ} (hk : 0 < k.re) {f : Plane → ℂ} {B : ℝ≥0}
    (hB : ∀ y, ‖f y‖ ≤ B) (y : Plane) :
    ‖potC k f y‖ ≤ B * ∫ v, ker0 k v := by
  have h1 : ∀ x, ‖greenC k (y - x) * f x‖ ≤ ker0 k (y - x) * B := fun x => by
    rw [norm_mul]
    exact mul_le_mul (norm_greenC_le k _) (hB x) (norm_nonneg _) (ker0_nonneg k _)
  have hint : Integrable fun x => ker0 k (y - x) * (B : ℝ) :=
    ((integrable_ker0 hk).comp_sub_left y).mul_const _
  calc ‖potC k f y‖ = ‖∫ x, greenC k (y - x) * f x‖ := rfl
    _ ≤ ∫ x, ker0 k (y - x) * B := norm_integral_le_of_norm_le hint (Eventually.of_forall h1)
    _ = B * ∫ v, ker0 k v := by
        rw [integral_mul_const, integral_sub_left_eq_self (ker0 k) (μ := volume) y, mul_comm]

/-- For a bounded source the real form of the local field bound gives the bound in `[0, ∞]`. -/
theorem lintegral_fderiv_rpow_le_of_integral {k : ℂ} (hk : 0 < k.re) {f : Plane → ℂ}
    (hfm : Measurable f) {B : ℝ≥0} (hB : ∀ y, ‖f y‖ ≤ B) {n : Fin 2 → ℤ} {q R : ℝ}
    (hq : 0 ≤ q)
    (h : ∫ y in unitSquare n, (‖potC k f y‖ ^ q + ‖fderiv ℝ (potC k f) y‖ ^ q) ≤ R) :
    ∫⁻ y in unitSquare n, ‖fderiv ℝ (potC k f) y‖ₑ ^ q ≤ ENNReal.ofReal R := by
  have hL := lipschitzWith_potC hk hfm hB
  set P := (B : ℝ) * ∫ v, ker0 k v with hP
  set L : ℝ≥0 := B * (∫⁻ v, ENNReal.ofReal (kerD k v)).toNNReal with hLdef
  set G : Plane → ℝ := fun y => ‖potC k f y‖ ^ q + ‖fderiv ℝ (potC k f) y‖ ^ q with hG
  have hGm : Measurable G :=
    ((hL.continuous.measurable.norm).pow_const q).add
      (((measurable_fderiv ℝ (potC k f)).norm).pow_const q)
  have hG0 : ∀ y, 0 ≤ G y := fun y => by positivity
  have hGb : ∀ y, G y ≤ P ^ q + (L : ℝ) ^ q := fun y => by
    have h1 : ‖potC k f y‖ ≤ P := norm_potC_le_of_bound hk hB y
    have h2 : ‖fderiv ℝ (potC k f) y‖ ≤ L := norm_fderiv_le_of_lipschitz ℝ hL
    exact add_le_add (Real.rpow_le_rpow (norm_nonneg _) h1 hq)
      (Real.rpow_le_rpow (norm_nonneg _) h2 hq)
  have hint : IntegrableOn G (unitSquare n) := by
    refine Integrable.mono' (g := fun _ => P ^ q + (L : ℝ) ^ q) ?_
      hGm.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    · exact integrableOn_const (by rw [OneSiteSobolev.volume_unitSquare]; exact ENNReal.one_ne_top)
    · rw [Real.norm_of_nonneg (hG0 y)]
      exact hGb y
  calc ∫⁻ y in unitSquare n, ‖fderiv ℝ (potC k f) y‖ₑ ^ q
      ≤ ∫⁻ y in unitSquare n, ENNReal.ofReal (G y) := by
        refine lintegral_mono fun y => ?_
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq]
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [hG]
        have : 0 ≤ ‖potC k f y‖ ^ q := by positivity
        linarith
    _ = ENNReal.ofReal (∫ y in unitSquare n, G y) :=
        (ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hG0)).symm
    _ ≤ ENNReal.ofReal R := ENNReal.ofReal_le_ofReal h

/-! ### The local bound for a site -/

/-- **The local bound for a site** (paper, (F2) at lines 1245–1246): for a site in units with
`|log t| ≤ 1`, a coordinate `ξ` bounded by `C` on the disk of radius `ρ` about the mark and `z` in
the disk of radius `ρ/2`, on every unit square `Q`
`∫_Q |∂_m G(e^{2z}) (ξ(z) μ)|^{2+g} ≤ (C' g^{−C'} L((Re e^z) dist(x, Q)))^{2+g}`. -/
theorem lintegral_freeGradC_src_le (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (β C : ℝ) (hβ : 0 < β)
    (hC : 0 < C) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ ν : ℝ, 0 < ν → ν ≤ 1 / 2 → ∀ᶠ g in 𝓝[>] 0,
      ∀ (t : ℝ) (x : Plane) (Cc σ : Plane → ℝ), SiteHyp g ν β t x Cc σ → |Real.log t| ≤ 1 →
      ∀ ξ : ℂ → Plane → ℂ, (∀ z, Measurable (ξ z)) →
      (∀ z ∈ ball ((Real.log (pole (Cc + σ)) : ℝ) : ℂ) ρ, ∀ y, ‖ξ z y‖ ≤ C) →
      ∀ z ∈ ball ((Real.log (pole (Cc + σ)) : ℝ) : ℂ) (ρ / 2), ∀ (m : Fin 2) (n : Fin 2 → ℤ),
        ∫⁻ y in unitSquare n, ‖(freeGradC m (Complex.exp (2 * z))
            (toL2CFun fun y' => ξ z y' * dens (Cc + σ) y') : Plane → ℂ) y‖ₑ ^ (2 + g) ≤
          ENNReal.ofReal ((C' * g ^ (-C') *
            Lfun ((Complex.exp z).re * infDist x (unitSquare n))) ^ (2 + g)) := by
  obtain ⟨C', hC', hF⟩ := OneSiteSobolev.field_sobolev_le_aux ρ hρ hρ1 β C hβ hC
  refine ⟨C', hC', fun ν hν hν2 => ?_⟩
  filter_upwards [hF ν hν hν2, self_mem_nhdsWithin] with g hFg (hg : 0 < g)
  intro t x Cc σ H hlogt ξ hξm hbound z hz m n
  have hzim : |z.im| ≤ 7 / 10 := by
    have h1 : |z.im| < ρ / 2 := by
      have h2 := mem_ball.1 hz
      rw [Complex.dist_eq] at h2
      calc |z.im| = |(z - ((Real.log (pole (Cc + σ)) : ℝ) : ℂ)).im| := by simp
        _ ≤ ‖z - ((Real.log (pole (Cc + σ)) : ℝ) : ℂ)‖ := Complex.abs_im_le_norm _
        _ < ρ / 2 := h2
    linarith
  have hk : 0 < (Complex.exp z).re := re_pos_of_mem_sector (exp_mem_sector_of_im_le hzim)
  have hdm : Measurable (dens (Cc + σ)) :=
    OneSiteGaps.measurable_dens (H.core_meas.add H.tail_meas)
  set f : Plane → ℂ := fun y' => ξ z y' * dens (Cc + σ) y' with hf
  have hfm : Measurable f := (hξm z).mul (Complex.measurable_ofReal.comp hdm)
  have hq : (0 : ℝ) < 2 + g := by linarith
  by_cases hf2 : MemLp f 2
  · rw [show toL2CFun f = hf2.toLp f by simp [toL2CFun, hf2]]
    refine lintegral_freeGradC_rpow_le hzim hfm hf2 hq (fun N => ?_) m
    set ξN : ℂ → Plane → ℂ := fun w y =>
      if ‖ξ w y * dens (Cc + σ) y‖ ≤ (N : ℝ) then ξ w y else 0 with hξN
    have hξNm : ∀ w, Measurable (ξN w) := fun w =>
      Measurable.ite (measurableSet_le
        ((hξm w).mul (Complex.measurable_ofReal.comp hdm)).norm measurable_const)
        (hξm w) measurable_const
    have hξNb : ∀ w ∈ ball ((Real.log (pole (Cc + σ)) : ℝ) : ℂ) ρ, ∀ y, ‖ξN w y‖ ≤ C := by
      intro w hw y
      simp only [hξN]
      split_ifs
      · exact hbound w hw y
      · simpa using hC.le
    have heq : (fun y' => ξN z y' * dens (Cc + σ) y') = truncFn N f := by
      funext y'
      simp only [hξN, truncFn, hf]
      split_ifs <;> simp
    have hR := hFg t x Cc σ H hlogt ξN hξNm hξNb z hz n
    rw [heq] at hR
    have hNb : ∀ y, ‖truncFn N f y‖ ≤ ((N : ℝ≥0) : ℝ) := fun y => by
      rw [NNReal.coe_natCast]; exact norm_truncFn_le_bound (Nat.cast_nonneg N) f y
    exact lintegral_fderiv_rpow_le_of_integral hk (measurable_truncFn hfm N) hNb hq.le hR
  · rw [show toL2CFun f = 0 by simp [toL2CFun, hf2], map_zero]
    have h0 : ∫⁻ y in unitSquare n, ‖((0 : L2C) : Plane → ℂ) y‖ₑ ^ (2 + g) = 0 := by
      refine (lintegral_congr_ae (ae_restrict_of_ae ?_)).trans lintegral_zero
      filter_upwards [Lp.coeFn_zero (E := ℂ) (p := 2) (μ := volume)] with y hy
      rw [hy, Pi.zero_apply, eNorm_zero, ENNReal.zero_rpow_of_pos hq]
    rw [h0]
    exact zero_le

/-! ### The gradient columns of a band -/

namespace BandSites

theorem bs_Y_eq {ι : Type*} (S : BandSites ι) (i : ι) :
    S.bs (S.Y i) = rescale S.κ 0 (S.C i) + rescale S.κ 0 (S.σ i) := by
  rw [S.bs_eq_rescale, BandSites.Y]
  exact OneSiteBasic.rescale_add _ _ _ _

/-- **The local bound for the gradient columns** (paper, (F2) in band units): for an active site
`i` whose band-unit well satisfies the site hypotheses, `z` in the disk of radius `ρ/2` about its
mark and every unit square `Q`,
`∫_Q |∂_m u_i(z)|^{2+g} ≤ (C g^{−C} L((Re e^z) dist(κx_i, Q)))^{2+g}`. -/
theorem lintegral_gradCol_le (κc : BandConsts) (hρ : 0 < κc.ρ) (hρ1 : κc.ρ ≤ 1) (β : ℝ)
    (hβ : 0 < β) (hCξ : 0 < κc.Cξ) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ ν : ℝ, 0 < ν → ν ≤ 1 / 2 → ∀ᶠ g in 𝓝[>] 0,
      ∀ (ι : Type) [Fintype ι] (S : BandSites ι), S.VecHyp κc → ∀ i,
      SiteHyp g ν β (S.t i) (S.x i) (S.C i) (S.σ i) → |Real.log (S.t i / S.κ)| ≤ 1 →
      ∀ z ∈ siteDisk (S.bs (S.Y i)) (κc.ρ / 2), ∀ (m : Fin 2) (n : Fin 2 → ℤ),
        ∫⁻ y in unitSquare n, ‖(S.gradCol κc m i z : Plane → ℂ) y‖ₑ ^ (2 + g) ≤
          ENNReal.ofReal ((C' * g ^ (-C') *
            Lfun ((Complex.exp z).re * infDist (S.xb i) (unitSquare n))) ^ (2 + g)) := by
  obtain ⟨C', hC', hB⟩ := lintegral_freeGradC_src_le κc.ρ hρ hρ1 β κc.Cξ hβ hCξ
  refine ⟨C', hC', fun ν hν hν2 => ?_⟩
  filter_upwards [hB ν hν hν2] with g hg ι _ S h i H hlogt z hz m n
  have H' := H.rescale_origin h.κ_pos
  have hY := bs_Y_eq S i
  have hb : ∀ w ∈ ball ((Real.log (pole (rescale S.κ 0 (S.C i) + rescale S.κ 0 (S.σ i))) : ℝ) :
      ℂ) κc.ρ, ∀ y, ‖(S.bandVec h i).ξ w y‖ ≤ κc.Cξ := by
    rw [← hY]
    exact (S.bandVec h i).bound
  have hz' : z ∈ ball ((Real.log (pole (rescale S.κ 0 (S.C i) + rescale S.κ 0 (S.σ i))) : ℝ) :
      ℂ) (κc.ρ / 2) := by
    rw [← hY]
    exact hz
  have key := hg (S.t i / S.κ) (S.κ • S.x i) _ _ H' hlogt (S.bandVec h i).ξ
    (S.bandVec h i).measurable hb z hz' m n
  rw [← hY] at key
  rw [LTSmallExp.Comparison.BandSites.gradCol, S.actSrc_eq h]
  exact key

end BandSites

end LTSmallExp.Comparison.Cubes
