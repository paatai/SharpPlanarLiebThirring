import LTSmallExp.Comparison.Reduction.BandData
import LTSmallExp.Comparison.Reduction.Residual

/-!
# (res) in band units

The statement (res) of `Reduction/Residual.lean` is in physical units at the physical momentum
`k ∈ [κe^{−d}, κe^{d}]`. In band units (`y ↦ κy`, `Config.bandScale κ`) at the band momentum
`e^x`, `|x| ≤ d`, with the band-unit test `f_R ∈ L²` and its physical version `κ f_R(κ·)`, every
term is invariant under the dilation: the site measures, `∫ D_m u²`, `∫ θ f_R²`, `∫ Z_κ u²` and
`⟪s_R, u⟫`, with `u = G_{e^x} √R̂ f_R` equal a.e. to the physical field at `y/κ`.
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace LTSmallExp.Comparison.BandGaps.ResBand

open LTFixedRank (L2)

variable {ι : Type*} [Fintype ι]

/-- The band-unit residual field `u = G_{e^x} √R̂ f_R`, `R̂ = bandScale κ_n R`. -/
def resFieldBand (cfg : Config ι) (g : ℝ) (n : ℤ) (x : ℝ) (fR : L2) : L2 :=
  LTFixedRank.resolvent 0 (Real.exp x)
    (bddMulL2 (fun y => Real.sqrt (Config.bandScale (bandMom g n) (cfg.R g) y)) fR)

/-! ### Multiplication by a bounded function -/

private theorem coeFn_bddMulL2 {T : Plane → ℝ} {b : ℝ} (hTm : Measurable T)
    (hTb : ∀ y, |T y| ≤ b) (f : L2) :
    (bddMulL2 T f : Plane → ℝ) =ᵐ[volume] fun y => T y * f y := by
  have h : Measurable T ∧ ∃ b : ℝ, ∀ y, |T y| ≤ b := ⟨hTm, b, hTb⟩
  rw [bddMulL2, dite_eq_left h]
  exact LTFixedRank.coeFn_mulL2 h.1 h.2.choose_spec f

private theorem inner_bddMulL2 {T : Plane → ℝ} {b : ℝ} (hTm : Measurable T)
    (hTb : ∀ y, |T y| ≤ b) (f g : L2) : ⟪bddMulL2 T f, g⟫_ℝ = ∫ y, T y * f y * g y := by
  have h : Measurable T ∧ ∃ b : ℝ, ∀ y, |T y| ≤ b := ⟨hTm, b, hTb⟩
  rw [bddMulL2, dite_eq_left h]
  exact LTFixedRank.inner_mulL2 h.1 h.2.choose_spec f g

/-! ### Dilations -/

variable {κ : ℝ}

/-- The substitution `y = κw`: `∫ F = ∫ κ² F(κ·)` for `κ > 0` (no integrability needed). -/
theorem integral_eq_comp_smul_of_pos (hκ : 0 < κ) (F : Plane → ℝ) :
    ∫ y, F y = ∫ w, κ ^ 2 * F (κ • w) := by
  rw [integral_const_mul, Measure.integral_comp_smul, finrank_euclideanSpace_fin, smul_eq_mul,
    abs_of_pos (by positivity), ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- `∫ κ⁻² X(y/κ) F(y/κ) dy = ∫ X F`. -/
theorem integral_bandScale_mul (hκ : 0 < κ) (X F : Plane → ℝ) :
    ∫ y, Config.bandScale κ X y * F (κ⁻¹ • y) = ∫ w, X w * F w := by
  simp only [Config.bandScale, mul_assoc]
  rw [integral_const_mul, Measure.integral_comp_inv_smul (μ := volume) (fun w => X w * F w) κ,
    finrank_euclideanSpace_fin, smul_eq_mul, abs_of_pos (by positivity), ← mul_assoc,
    inv_mul_cancel₀ (by positivity), one_mul]

/-- The dilation preserves the mass. -/
theorem mass_bandScale (hκ : 0 < κ) (Y : Plane → ℝ) : mass (Config.bandScale κ Y) = mass Y := by
  have h := integral_bandScale_mul hκ Y fun _ => 1
  simp only [mul_one] at h
  exact h

/-- The density of the dilated well: `ρ_{bandScale κ Y}(y) = κ⁻² ρ_Y(y/κ)`. -/
theorem dens_bandScale (hκ : 0 < κ) (Y : Plane → ℝ) (y : Plane) :
    dens (Config.bandScale κ Y) y = (κ ^ 2)⁻¹ * dens Y (κ⁻¹ • y) := by
  rw [dens, dens, mass_bandScale hκ, Config.bandScale, mul_div_assoc]

/-- `∫ F dμ_Y = ∫ max(ρ_Y, 0) F`, with the density `ρ_Y = Y / mass Y` of the site measure. -/
theorem integral_siteMeasure_eq {Y : Plane → ℝ} (hY : Measurable Y) (F : Plane → ℝ) :
    ∫ y, F y ∂siteMeasure Y = ∫ y, max (dens Y y) 0 * F y := by
  rw [siteMeasure, integral_withDensity_eq_integral_toReal_smul
    (OneSiteGaps.measurable_dens hY).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal', smul_eq_mul]

/-- The site measure of the dilated well `κ⁻²Y(·/κ)` is the image of `μ_Y` under `w ↦ κw`:
`∫ F(y/κ) dμ_{bandScale κ Y}(y) = ∫ F dμ_Y` for every `F`. -/
theorem integral_siteMeasure_bandScale (hκ : 0 < κ) {Y : Plane → ℝ} (hY : Measurable Y)
    (F : Plane → ℝ) :
    ∫ y, F (κ⁻¹ • y) ∂siteMeasure (Config.bandScale κ Y) = ∫ w, F w ∂siteMeasure Y := by
  have hYs : Measurable (Config.bandScale κ Y) :=
    measurable_const.mul (hY.comp (measurable_const_smul κ⁻¹))
  have hpt : ∀ y, max (dens (Config.bandScale κ Y) y) 0 * F (κ⁻¹ • y) =
      (κ ^ 2)⁻¹ * (max (dens Y (κ⁻¹ • y)) 0 * F (κ⁻¹ • y)) := fun y => by
    rw [dens_bandScale hκ, ← mul_assoc, mul_max_of_nonneg _ _ (by positivity), mul_zero]
  rw [integral_siteMeasure_eq hYs, integral_siteMeasure_eq hY, integral_congr_ae
    (Eventually.of_forall hpt), integral_const_mul,
    Measure.integral_comp_inv_smul (μ := volume) (fun w => max (dens Y w) 0 * F w) κ,
    finrank_euclideanSpace_fin, smul_eq_mul, abs_of_pos (by positivity), ← mul_assoc,
    inv_mul_cancel₀ (by positivity), one_mul]

/-- The site measures are absolutely continuous. -/
theorem siteMeasure_absolutelyContinuous (Y : Plane → ℝ) : siteMeasure Y ≪ volume :=
  withDensity_absolutelyContinuous _ _

/-- `√(bandScale κ X)(κw) = κ⁻¹ √X(w)`. -/
theorem sqrt_bandScale_smul (hκ : 0 < κ) (X : Plane → ℝ) (w : Plane) :
    Real.sqrt (Config.bandScale κ X (κ • w)) = κ⁻¹ * Real.sqrt (X w) := by
  rw [Config.bandScale, inv_smul_smul₀ hκ.ne', Real.sqrt_mul (by positivity), Real.sqrt_inv,
    Real.sqrt_sq hκ.le]

/-- The physical version `κ f_R(κ·)` of a band-unit test `f_R ∈ L²` is in `L²`. -/
theorem memLp_dilate (hκ : κ ≠ 0) (fR : L2) :
    MemLp (fun w => κ * (fR : Plane → ℝ) (κ • w)) 2 volume := by
  have hm : AEStronglyMeasurable (fun w => (fR : Plane → ℝ) (κ • w)) volume :=
    (Lp.aestronglyMeasurable fR).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_smul volume hκ)
  have h2 : MemLp (fun w => (fR : Plane → ℝ) (κ • w)) 2 volume := by
    rw [memLp_two_iff_integrable_sq hm]
    exact (integrable_comp_smul_iff volume (fun y => (fR : Plane → ℝ) y ^ 2) hκ).2
      ((memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable fR)).1 (Lp.memLp fR))
  exact h2.const_mul κ

/-- `G_u(κz) = G_{uκ}(z)` for `κ > 0`. -/
theorem freeKernel_smul_of_pos (hκ : 0 < κ) (u : ℝ) (z : Plane) :
    LTFixedRank.freeKernel u (κ • z) = LTFixedRank.freeKernel (u * κ) z := by
  simp only [LTFixedRank.freeKernel, norm_smul, Real.norm_eq_abs, abs_of_pos hκ, mul_assoc]

/-! ### The band-unit residual field -/

/-- `√R̂` is measurable, `R̂ = bandScale κ R`. -/
theorem measurable_sqrt_bandScale_R (cfg : Config ι) {g : ℝ} (hb : cfg.Basic g) (κ : ℝ) :
    Measurable fun y => Real.sqrt (Config.bandScale κ (cfg.R g) y) :=
  (measurable_const.mul ((cfg.measurable_R g hb).comp (measurable_const_smul κ⁻¹))).sqrt

omit [Fintype ι] in
/-- `√R̂` is bounded, `R̂ = bandScale κ R`. -/
theorem abs_sqrt_bandScale_R_le (cfg : Config ι) {g : ℝ} (hb : cfg.Basic g) (κ : ℝ) :
    ∃ b, ∀ y, |Real.sqrt (Config.bandScale κ (cfg.R g) y)| ≤ b := by
  obtain ⟨M, hM⟩ := hb.V_bdd
  refine ⟨Real.sqrt ((κ ^ 2)⁻¹ * M), fun y => ?_⟩
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (cfg.R_le_V g hb.V_nonneg _).trans (hM ⟨_, rfl⟩)

/-- The dilated field is the physical field at `y/κ`: `G_{e^x} √R̂ f_R (y) = u(y/κ)` for a.e.
`y`, with `R̂ = bandScale κ R`, `u = G_k √R f`, `k = κe^x` and the physical test
`f(w) = κ f_R(κw)`. -/
theorem resolvent_sqrt_bandScale_ae_eq (cfg : Config ι) {g : ℝ} (hb : cfg.Basic g) (hκ : 0 < κ)
    (x : ℝ) (fR : L2) :
    (LTFixedRank.resolvent 0 (Real.exp x)
        (bddMulL2 (fun y => Real.sqrt (Config.bandScale κ (cfg.R g) y)) fR) : Plane → ℝ)
      =ᵐ[volume] fun y =>
        cfg.resField g (κ * Real.exp x) (fun w => κ * (fR : Plane → ℝ) (κ • w)) (κ⁻¹ • y) := by
  obtain ⟨b, hRb⟩ := abs_sqrt_bandScale_R_le cfg hb κ
  filter_upwards [resolvent_zero_ae_eq (Real.exp_pos x)
    (bddMulL2 (fun y => Real.sqrt (Config.bandScale κ (cfg.R g) y)) fR)] with y hy
  rw [hy, Config.resField, srcPot]
  have hc : ∫ y', LTFixedRank.freeKernel (Real.exp x) (y - y') *
      (bddMulL2 (fun y => Real.sqrt (Config.bandScale κ (cfg.R g) y)) fR : Plane → ℝ) y' =
      ∫ y', LTFixedRank.freeKernel (Real.exp x) (y - y') *
        (Real.sqrt (Config.bandScale κ (cfg.R g) y') * (fR : Plane → ℝ) y') := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_bddMulL2 (measurable_sqrt_bandScale_R cfg hb κ) hRb fR] with y' h'
    rw [h']
  rw [hc]
  conv_lhs => rw [integral_eq_comp_smul_of_pos hκ]
  congr 1
  funext w
  rw [show y - κ • w = κ • (κ⁻¹ • y - w) by rw [smul_sub, smul_inv_smul₀ hκ.ne'],
    freeKernel_smul_of_pos hκ, sqrt_bandScale_smul hκ, Config.resSrc, mul_comm (Real.exp x) κ]
  field_simp

open Classical in
/-- **(res) in band units** (paper, lines 1491–1506, after the dilation `y ↦ κy`). -/
theorem res_band : ∀ c β ν c₀ CZ : ℝ, 0 < c → 0 < β → ν ≤ 1 / 2 → 0 < c₀ → 0 < CZ →
    ∀ m : ℕ, ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g →
      cfg.Hyp g c β ν c₀ → ∀ (n : ℤ) (x : ℝ), |x| ≤ Scales.d₀' g → ∀ fR : L2,
        (∑ j ∈ Finset.univ.filter (fun j => cfg.IsSlow g (bandMom g n) j),
            ∫ y, (resFieldBand cfg g n x fR : Plane → ℝ) y ^ 2
              ∂siteMeasure (Config.bandScale (bandMom g n) (cfg.Y g j))) +
          (∑ j ∈ cfg.active g (bandMom g n),
            ∫ y, ((resFieldBand cfg g n x fR : Plane → ℝ) y -
                ∫ y', (resFieldBand cfg g n x fR : Plane → ℝ) y'
                  ∂siteMeasure (Config.bandScale (bandMom g n) (cfg.Y g j))) ^ 2
              ∂siteMeasure (Config.bandScale (bandMom g n) (cfg.Y g j))) +
          ∫ y, Config.bandScale (bandMom g n) (cfg.innerMid g n) y *
            (resFieldBand cfg g n x fR : Plane → ℝ) y ^ 2 ≤
        g ^ m * ((∫ y, cfg.θ g c₀ ((bandMom g n)⁻¹ • y) * (fR : Plane → ℝ) y ^ 2) +
          (∫ y, Config.bandScale (bandMom g n)
              (fun y => ∑ j ∈ Finset.univ.filter (fun j => g ^ 3 ≤ cfg.pl g j / bandMom g n),
                cfg.Zj g CZ j y) y * (resFieldBand cfg g n x fR : Plane → ℝ) y ^ 2) +
          Scales.τ g *
            ⟪bddMulL2 (fun y => Real.sqrt (Config.bandScale (bandMom g n) (cfg.R g) y)) fR,
              resFieldBand cfg g n x fR⟫_ℝ) := by
  intro c β ν c₀ CZ hc hβ hν hc₀ hCZ m
  filter_upwards [res c β ν c₀ CZ hc hβ hν hc₀ hCZ m] with g hg
  intro ι _ cfg hb hH n x hx fR
  have hκ : 0 < bandMom g n := Real.exp_pos _
  have hxd := abs_le.1 hx
  have H := hg ι cfg hb hH n (bandMom g n * Real.exp x)
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hxd.1) hκ.le)
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hxd.2) hκ.le)
    (fun w => bandMom g n * (fR : Plane → ℝ) (bandMom g n • w)) (memLp_dilate hκ.ne' fR)
  set κ := bandMom g n
  set f : Plane → ℝ := fun w => κ * (fR : Plane → ℝ) (κ • w) with hf
  set U := cfg.resField g (κ * Real.exp x) f with hU
  set u := (resFieldBand cfg g n x fR : Plane → ℝ) with hu_def
  have hu : u =ᵐ[volume] fun y => U (κ⁻¹ • y) := resolvent_sqrt_bandScale_ae_eq cfg hb hκ x fR
  have hμ : ∀ j, u =ᵐ[siteMeasure (Config.bandScale κ (cfg.Y g j))] fun y => U (κ⁻¹ • y) :=
    fun j => (siteMeasure_absolutelyContinuous _).ae_le hu
  have hmean : ∀ j, ∫ y', u y' ∂siteMeasure (Config.bandScale κ (cfg.Y g j)) =
      ∫ y', U y' ∂siteMeasure (cfg.Y g j) := fun j =>
    (integral_congr_ae (hμ j)).trans (integral_siteMeasure_bandScale hκ (cfg.measurable_Y g hb j) U)
  have eS : ∀ j, ∫ y, u y ^ 2 ∂siteMeasure (Config.bandScale κ (cfg.Y g j)) =
      ∫ y, U y ^ 2 ∂siteMeasure (cfg.Y g j) := fun j => by
    refine (integral_congr_ae ?_).trans
      (integral_siteMeasure_bandScale hκ (cfg.measurable_Y g hb j) fun w => U w ^ 2)
    filter_upwards [hμ j] with y hy
    rw [hy]
  have eA : ∀ j, ∫ y, (u y - ∫ y', u y' ∂siteMeasure (Config.bandScale κ (cfg.Y g j))) ^ 2
        ∂siteMeasure (Config.bandScale κ (cfg.Y g j)) =
      ∫ y, (U y - ∫ y', U y' ∂siteMeasure (cfg.Y g j)) ^ 2 ∂siteMeasure (cfg.Y g j) := fun j => by
    rw [hmean j]
    refine (integral_congr_ae ?_).trans (integral_siteMeasure_bandScale hκ
      (cfg.measurable_Y g hb j) fun w => (U w - ∫ y', U y' ∂siteMeasure (cfg.Y g j)) ^ 2)
    filter_upwards [hμ j] with y hy
    rw [hy]
  have eW : ∀ X : Plane → ℝ, ∫ y, Config.bandScale κ X y * u y ^ 2 = ∫ y, X y * U y ^ 2 :=
    fun X => by
      refine (integral_congr_ae ?_).trans (integral_bandScale_mul hκ X fun w => U w ^ 2)
      filter_upwards [hu] with y hy
      rw [hy]
  have eθ : ∫ y, cfg.θ g c₀ (κ⁻¹ • y) * (fR : Plane → ℝ) y ^ 2 = ∫ y, cfg.θ g c₀ y * f y ^ 2 := by
    conv_lhs => rw [integral_eq_comp_smul_of_pos hκ]
    congr 1
    funext w
    rw [inv_smul_smul₀ hκ.ne', hf]
    ring
  obtain ⟨b, hRb⟩ := abs_sqrt_bandScale_R_le cfg hb κ
  have eI : ⟪bddMulL2 (fun y => Real.sqrt (Config.bandScale κ (cfg.R g) y)) fR,
      resFieldBand cfg g n x fR⟫_ℝ =
      srcInner (κ * Real.exp x) (cfg.resSrc g f) (cfg.resSrc g f) := by
    rw [inner_bddMulL2 (measurable_sqrt_bandScale_R cfg hb κ) hRb, srcInner]
    calc _ = ∫ y, Real.sqrt (Config.bandScale κ (cfg.R g) y) * (fR : Plane → ℝ) y *
          U (κ⁻¹ • y) := by
          refine integral_congr_ae ?_
          filter_upwards [hu] with y hy
          rw [← hu_def, hy]
      _ = _ := by
          conv_lhs => rw [integral_eq_comp_smul_of_pos hκ]
          congr 1
          funext w
          rw [inv_smul_smul₀ hκ.ne', sqrt_bandScale_smul hκ, Config.resSrc, hU, Config.resField,
            hf]
          field_simp
  rw [Finset.sum_congr rfl fun j _ => eS j, Finset.sum_congr rfl fun j _ => eA j, eW, eW, eθ, eI]
  exact H

end LTSmallExp.Comparison.BandGaps.ResBand
