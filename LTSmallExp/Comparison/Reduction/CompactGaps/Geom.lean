import LTSmallExp.Comparison.Reduction.BandGaps.GapGeom
import LTSmallExp.Comparison.Reduction.BandGaps.UGram
import LTSmallExp.Comparison.Reduction.CompactBandGeom

/-!
# The gaps of the band form: the geometric facts of the bands of a compact configuration

For small `g` the band `n` of a compact configuration satisfies `GapGeom` at every real
`x ∈ [−11d/20, 11d/20]`, with `ε_D = e^{−J}` and `ηR = g` (paper, lines 1438–1449 and 1712).

A compact configuration has no tails, no inner weights, no `D_m` and no residual, and `θ = Z_κ = 0`,
`α = 1`: the fields on these pieces hold trivially, the form bound of `D_m = 0` holds with any
`ε_D ≥ 0`, both sides of (res) vanish, and `α² = 1 + τ/10` is not needed since there is no
residual. The site hypotheses (`CompactConfig.siteHyp`) give `BandWell` for every site, the marks
are those of the classes, `q` is bounded since `C_j ≤ V`, the cores of two nonfast sites are
`A/4 ≥ K/4`-separated by the packing (`le_dist_of_bs_C_ne_zero`, with `e^{2d} ≤ 2`) and have mass
at most `6πg ≤ 1` (`mass_bs_C_le`).
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L2 H1 toL2)
open BandGaps

namespace CompactGapGeom

variable {ι : Type*} [Fintype ι] (cc : CompactConfig ι) {g β ν : ℝ}

theorem dens_C_nonneg (hh : cc.Hyp g β ν) (j : ι) (y : Plane) : 0 ≤ dens (cc.C j) y :=
  div_nonneg ((cc.siteHyp hh j).core_nonneg y) (integral_nonneg (cc.siteHyp hh j).core_nonneg)

theorem measurable_qb (hh : cc.Hyp g β ν) (n : ℤ) : Measurable (cc.bandSites g n).qb := by
  unfold BandSites.qb BandSites.bs fastWeight dens
  exact ugram_measurable_bandScale (measurable_const.mul (Finset.measurable_sum _ fun j _ =>
    (cc.siteHyp hh j).core_meas.div_const _))

theorem qb_nonneg (hh : cc.Hyp g β ν) (hg : 0 ≤ g) (n : ℤ) (y : Plane) :
    0 ≤ (cc.bandSites g n).qb y :=
  ugram_bandScale_nonneg (fun y => mul_nonneg hg (Finset.sum_nonneg fun j _ =>
    dens_C_nonneg cc hh j y)) y

theorem qb_bdd (hh : cc.Hyp g β ν) (n : ℤ) : ∃ B, ∀ y, (cc.bandSites g n).qb y ≤ B := by
  obtain ⟨MV, hMV⟩ := hh.V_bdd
  have key : ∀ (s : Finset ι) (y : Plane),
      fastWeight g cc.C s y ≤ |g| * ∑ j ∈ s, MV / mass (cc.C j) := by
    intro s y
    calc fastWeight g cc.C s y = g * ∑ j ∈ s, dens (cc.C j) y := rfl
      _ ≤ |g| * ∑ j ∈ s, dens (cc.C j) y := mul_le_mul_of_nonneg_right (le_abs_self g)
          (Finset.sum_nonneg fun j _ => dens_C_nonneg cc hh j y)
      _ ≤ |g| * ∑ j ∈ s, MV / mass (cc.C j) := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_right
            ((cc.C_le_V hh j y).trans (hMV ⟨y, rfl⟩))
            (integral_nonneg (cc.siteHyp hh j).core_nonneg))
          (abs_nonneg g)
  exact ⟨_, fun y => show Config.bandScale _ (fastWeight g cc.C _) y ≤ _ from
    ugram_bandScale_le (key _) y⟩

theorem bs_σ (n : ℤ) (a : ι) :
    (cc.bandSites g n).bs ((cc.bandSites g n).σ a) = 0 := by
  funext y
  show ((cc.bandSites g n).κ ^ 2)⁻¹ * 0 = 0
  exact mul_zero _

theorem pole_C_add_σ (n : ℤ) (i : ι) :
    pole ((cc.bandSites g n).C i + (cc.bandSites g n).σ i) = cc.t i :=
  (cc.bandSites_pl n i).symm

theorem bandWell (hh : cc.Hyp g β ν) (hν : ν ≤ 1 / 2) (hg : 0 < g) (n : ℤ) (i : ι) :
    BandWell g ν β (cc.t i) (bandMom g n) (cc.x i) (cc.C i) ((cc.bandSites g n).σ i) where
  hyp := cc.siteHyp hh i
  hν := hν
  hg := hg
  hκ := Real.exp_pos _
  bdd := by
    obtain ⟨B, hB⟩ := hh.V_bdd
    refine ⟨B, fun y => ?_⟩
    rw [cc.bandSites_σ n i, Pi.zero_apply, add_zero]
    exact (cc.C_le_V hh i y).trans (hB ⟨y, rfl⟩)

theorem mulSqrt_zero (f : L2) : mulSqrt (0 : Plane → ℝ) f = 0 := by
  have hT : Measurable fun y : Plane => Real.sqrt ((0 : Plane → ℝ) y) := by
    simp only [Pi.zero_apply, Real.sqrt_zero]
    exact measurable_const
  have hb : ∀ y : Plane, |Real.sqrt ((0 : Plane → ℝ) y)| ≤ 0 := fun y => by simp
  show bddMulL2 _ f = 0
  refine Lp.ext ?_
  filter_upwards [coeFn_bddMulL2 hT hb f, Lp.coeFn_zero ℝ 2 volume] with y h1 h2
  rw [h1, h2]
  simp

theorem siteMeasure_ac (Y : Plane → ℝ) : siteMeasure Y ≪ volume :=
  withDensity_absolutelyContinuous _ _

end CompactGapGeom

open CompactGapGeom

/-- **The bands of a compact configuration satisfy `GapGeom`** for small `g`, with `ε_D = e^{−J}`
and `ηR = g`. -/
theorem CompactConfig.eventually_gapGeom {β ν : ℝ} (hν : ν ≤ 1 / 2) (κc : BandConsts) :
    ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (cc : CompactConfig ι), cc.Hyp g β ν →
      cc.SiteVecs g κc → ∀ (n : ℤ) (x : ℝ),
        x ∈ Set.Icc (-(11 / 20 * Scales.d₀' g)) (11 / 20 * Scales.d₀' g) →
        GapGeom (cc.bandSites g n) κc ν β x (Real.exp (-Scales.J g)) g := by
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 20 by norm_num),
    GapGeomAux.eventually_d₀'_le (show (0 : ℝ) < 1 / 100 by norm_num),
    GapGeomAux.eventually_exp_neg_J_le one_pos (show (0 : ℝ) < 1 / 8 by norm_num)]
    with g hg hd hεD
  intro ι _ cc hh hsv n x hx
  obtain ⟨hg0, hg1⟩ := hg
  have hd0 : 0 ≤ Scales.d₀' g := (Scales.d₀'_pos hg0).le
  have hd2 : Real.exp (2 * Scales.d₀' g) ≤ 2 :=
    calc Real.exp (2 * Scales.d₀' g) ≤ Real.exp (Real.log 2) :=
          Real.exp_le_exp.2 (by linarith [Real.log_two_gt_d9])
      _ = 2 := Real.exp_log two_pos
  have hKA : Scales.K g / 4 ≤ Scales.A g / 4 := by
    have := (Scales.K_lt_J hg0 (by linarith)).trans (Scales.J_lt_A hg0 (by linarith))
    linarith
  have h6 : 6 * Real.pi * g ≤ 1 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  rw [one_mul] at hεD
  have hθ : (cc.bandSites g n).ext.θ = 0 := rfl
  have hZ : (cc.bandSites g n).ext.Z = 0 := rfl
  have hR := cc.bandSites_resPiece (g := g) n
  have hM := cc.bandSites_midPiece (g := g) n
  exact
    { vec := cc.bandSites_vecHyp hh hsv n
      disj := cc.bandSites_disj n
      wellA := fun i _ => bandWell cc hh hν hg0 n i
      wellS := fun j _ => bandWell cc hh hν hg0 n j
      pl_eq := fun i _ => cc.bandSites_pl n i
      markA := fun i hi => by
        rw [pole_C_add_σ]
        exact cc.mem_bandSites_active.1 hi
      markS := fun j hj => by
        rw [pole_C_add_σ]
        exact (cc.mem_bandSites_slow.1 hj).le
      x_mem := hx
      q_meas := measurable_qb cc hh n
      q_nonneg := qb_nonneg cc hh hg0.le n
      q_bdd := qb_bdd cc hh n
      θ_meas := by rw [hθ]; exact measurable_zero
      θ_nonneg := fun y => by rw [hθ]; exact le_rfl
      θ_bdd := ⟨0, fun y => by rw [hθ]; exact le_rfl⟩
      Z_meas := by rw [hZ]; exact measurable_zero
      Z_nonneg := fun y => by rw [hZ]; exact le_rfl
      Z_bdd := ⟨0, fun y => by rw [hZ]; exact le_rfl⟩
      R_eq := hR.symm
      R_meas := by rw [hR]; exact measurable_zero
      R_nonneg := fun y => by rw [hR]; exact le_rfl
      R_bdd := ⟨0, fun y => by rw [hR]; exact le_rfl⟩
      M_meas := by rw [hM]; exact measurable_zero
      M_nonneg := fun y => by rw [hM]; exact le_rfl
      M_bdd := ⟨0, fun y => by rw [hM]; exact le_rfl⟩
      innerW_nonneg := fun i _ => (cc.bandSites_innerW n i).ge
      α_sq := Or.inr hR
      C_meas := cc.measurable_bs_C hh n
      C_nonneg := cc.bs_C_nonneg hh n
      C_bdd := cc.bs_C_bdd hh n
      C_int := cc.integrable_bs_C hh hg0 hν n
      σ_meas := fun a => by rw [bs_σ]; exact measurable_zero
      σ_nonneg := fun a y => by rw [bs_σ]; exact le_rfl
      σ_bdd := fun a => ⟨0, fun y => by rw [bs_σ]; exact le_rfl⟩
      core_sep := fun a ha b hb hab y y' hy hy' =>
        hKA.trans (cc.le_dist_of_bs_C_ne_zero hh hd2 ((cc.mem_active_union_slow hd0 n a).1 ha)
          ((cc.mem_active_union_slow hd0 n b).1 hb) hab hy hy')
      core_mass := fun a _ => (cc.mass_bs_C_le hh hg0 hν n a).trans h6
      tail_sum := fun y => by
        rw [Finset.sum_eq_zero fun a _ => congrFun (bs_σ cc n a) y]
        positivity
      εD_nonneg := (Real.exp_pos _).le
      εD_le := hεD
      form_mid := fun w => by
        rw [hM]
        simp only [Pi.zero_apply, zero_mul, integral_zero]
        positivity
      res := fun fR => by
        have h0 : mulSqrt (cc.bandSites g n).resPiece fR = 0 := by
          rw [hR]
          exact mulSqrt_zero fR
        have hu : ∀ μ : Measure Plane, μ ≪ volume →
            (resolventL x (mulSqrt (cc.bandSites g n).resPiece fR) : Plane → ℝ) =ᵐ[μ] 0 :=
          fun μ hμ => hμ.ae_le (by rw [h0, map_zero]; exact Lp.coeFn_zero ℝ 2 volume)
        have hI : ∀ Y : Plane → ℝ,
            ∫ y, (resolventL x (mulSqrt (cc.bandSites g n).resPiece fR) : Plane → ℝ) y
              ∂siteMeasure Y = 0 :=
          fun Y => integral_eq_zero_of_ae (hu _ (siteMeasure_ac Y))
        have hS : ∀ Y : Plane → ℝ,
            ∫ y, (resolventL x (mulSqrt (cc.bandSites g n).resPiece fR) : Plane → ℝ) y ^ 2
              ∂siteMeasure Y = 0 :=
          fun Y => integral_eq_zero_of_ae ((hu _ (siteMeasure_ac Y)).mono fun y hy => by
            simp [hy])
        simp only [hI, sub_zero, hS, Finset.sum_const_zero, zero_add, hM, hθ, hZ,
          Pi.zero_apply, zero_mul, integral_zero]
        simp [h0] }

end LTSmallExp.Comparison
