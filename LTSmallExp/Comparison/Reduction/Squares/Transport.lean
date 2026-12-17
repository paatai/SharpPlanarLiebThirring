import LTSmallExp.Comparison.Reduction.Squares.ConfigFacts
import LTSmallExp.Comparison.Reduction.Squares.Dilation

/-!
# Completing the squares: (variance), (tails) and (very) in band units

The dilation `y ↦ κy` carries the physical statements `variance`, `tails` (paper, lines
1250–1264) and `veryFast` (lines 1508–1529) to the band forms `BandSites.VarianceB`,
`BandSites.TailsB` and `BandSites.VeryB` of `Squares/Interface.lean`: band disks, sources and
fields are the dilations of the physical ones (`varianceB_of`, `tailsB_of`, `veryB_of`). For
(very) the remainders are then absorbed: the `δ`-term into `g∫θ f_R²` (`resWeight_absorb`) and
the aperture means into `¼∫Z u²` (`apMean_absorb`).
-/

open MeasureTheory Set Metric Filter Topology
open scoped InnerProductSpace Pointwise

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L2 H1 toL2 toL2Fun innerU grad ofTest)
open AffineApprox Squares

namespace Squares.Transport

variable {κ : ℝ}

/-! ### Disks -/

theorem smul_ball_div (hκ : 0 < κ) (x : Plane) (L p : ℝ) :
    κ • ball x (L / p) = ball (κ • x) (L / (p / κ)) := by
  rw [smul_ball hκ.ne', Real.norm_of_nonneg hκ.le, div_div_eq_mul_div]
  congr 1
  ring

/-- The band-unit disks `B(κx_j, L/a_j)`, `a_j = p_j/κ`, are the dilations of the physical disks
`B(x_j, L/p_j)`. -/
theorem siteDisks_smul {ι : Type*} (hκ : 0 < κ) (s : Finset ι) (x : ι → Plane) (p : ι → ℝ)
    (L : ℝ) : siteDisks s (fun i => κ • x i) (fun i => p i / κ) L = κ • siteDisks s x p L := by
  simp only [siteDisks, Set.smul_set_iUnion₂, smul_ball_div hκ]

/-! ### Changes of variables -/

theorem setIntegral_smul_set (hκ : 0 < κ) (A : Set Plane) (F : Plane → ℝ) :
    ∫ y in κ • A, F y = κ ^ 2 * ∫ y in A, F (κ • y) := by
  rw [Measure.setIntegral_comp_smul_of_pos volume F A hκ, LTFixedRank.finrank_plane, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

theorem mass_bandScale (hκ : 0 < κ) (C : Plane → ℝ) : mass (Config.bandScale κ C) = mass C := by
  have h : Config.bandScale κ C = LTFixedRank.rescale κ 0 C := by
    funext y
    simp only [Config.bandScale, LTFixedRank.rescale, zero_add, inv_pow]
  rw [h, mass_rescale hκ]

theorem dens_bandScale (hκ : 0 < κ) (C : Plane → ℝ) :
    dens (Config.bandScale κ C) = Config.bandScale κ (dens C) := by
  funext y
  simp only [dens, mass_bandScale hκ, Config.bandScale, mul_div_assoc]

/-- The core variance is invariant: `Var_{μ}(f(κ ·)) = Var_{μ_κ} f`. -/
theorem coreVar_dilL2 (hκ : 0 < κ) (C : Plane → ℝ) (f : L2) :
    coreVar (dens C) (dilL2 κ f) = coreVar (dens (Config.bandScale κ C)) f := by
  have h1 : ∫ y, dilL2 κ f y ^ 2 * dens C y = ∫ y, f y ^ 2 * dens (Config.bandScale κ C) y := by
    calc ∫ y, dilL2 κ f y ^ 2 * dens C y = ∫ y, dens C y * dilL2 κ f y ^ 2 :=
          integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)
      _ = ∫ y, Config.bandScale κ (dens C) y * f y ^ 2 := integral_mul_sq_dilL2 hκ _ f
      _ = ∫ y, f y ^ 2 * dens (Config.bandScale κ C) y := by
          rw [dens_bandScale hκ]
          exact integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)
  have h2 : ∫ y, dilL2 κ f y * dens C y = ∫ y, f y * dens (Config.bandScale κ C) y := by
    rw [integral_dilL2_mul hκ, dens_bandScale hκ]
  simp only [coreVar, h1, h2]

/-- The core mean is invariant: `A_μ(w(κ ·)) = A_{μ_κ} w`. -/
theorem coreMean_dilH1 (hκ : 0 < κ) (C : Plane → ℝ) (w : H1) :
    coreMean (dens C) (dilH1 κ w) = coreMean (dens (Config.bandScale κ C)) w := by
  rw [coreMean, coreMean, toL2_dilH1 hκ, integral_dilL2_mul hκ, dens_bandScale hκ]

/-- The Dirichlet integral is invariant: `‖∇(w(κ ·))‖ = ‖∇w‖`. -/
theorem norm_grad_dilH1 (hκ : 0 < κ) (w : H1) : ‖grad (dilH1 κ w)‖ = ‖grad w‖ := by
  have h := inner_dilL2V hκ (grad w) (grad w)
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  have h2 : ‖dilL2V κ (grad w)‖ = κ⁻¹ * ‖grad w‖ := by
    have : ‖dilL2V κ (grad w)‖ ^ 2 = (κ⁻¹ * ‖grad w‖) ^ 2 := by rw [h, mul_pow, inv_pow]
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 this
  rw [grad_dilH1 hκ, norm_smul, Real.norm_of_nonneg hκ.le, h2, ← mul_assoc,
    mul_inv_cancel₀ hκ.ne', one_mul]

theorem setIntegral_grad_dilH1_siteDisks {ι : Type*} (hκ : 0 < κ) (s : Finset ι) (x : ι → Plane)
    (p : ι → ℝ) (L : ℝ) (w : H1) :
    ∫ y in siteDisks s x p L, ‖(grad (dilH1 κ w) : Plane → Plane) y‖ ^ 2 =
      ∫ y in siteDisks s (fun i => κ • x i) (fun i => p i / κ) L,
        ‖(grad w : Plane → Plane) y‖ ^ 2 := by
  rw [setIntegral_norm_sq_grad_dilH1 hκ, siteDisks_smul hκ]

/-- `κ² ∫_U e^{-80κ|y - x|} dy = ∫_{κU} e^{-80|y - κx|} dy`. -/
theorem setIntegral_exp_dist_smul (hκ : 0 < κ) (U : Set Plane) (x : Plane) (b : ℝ) :
    κ ^ 2 * ∫ y in U, Real.exp (-(b * κ * dist y x)) =
      ∫ y in κ • U, Real.exp (-(b * dist y (κ • x))) := by
  have e : ∀ y : Plane, Real.exp (-(b * dist (κ • y) (κ • x))) =
      Real.exp (-(b * κ * dist y x)) := fun y => by
    rw [dist_smul₀, Real.norm_of_nonneg hκ.le, mul_assoc]
  rw [setIntegral_smul_set hκ]
  simp only [e]

/-! ### Test functions and weak equations -/

/-- If `(−Δ + k²)u = s` weakly on `κU`, then `(−Δ + κ²k²)(u(κ ·)) = κ² s(κ ·)` weakly on `U`. -/
theorem weak_dilH1 (hκ : 0 < κ) {U : Set Plane} {k : ℝ} {src : Plane → ℝ} {u : H1}
    (hu : ∀ φ : LTSmallExp.testFunctions, tsupport (φ : Plane → ℝ) ⊆ κ • U →
      innerU k u (ofTest φ) = ∫ y, src y * (φ : Plane → ℝ) y) :
    ∀ φ : LTSmallExp.testFunctions, tsupport (φ : Plane → ℝ) ⊆ U →
      innerU (κ * k) (dilH1 κ u) (ofTest φ) =
        ∫ y, κ ^ 2 * src (κ • y) * (φ : Plane → ℝ) y := by
  intro φ hφ
  obtain ⟨ψ, hψ⟩ : ∃ ψ : LTFixedRank.testFunctions,
      ∀ z, (ψ : Plane → ℝ) z = (φ : Plane → ℝ) (κ⁻¹ • z) :=
    ⟨⟨fun z => (φ : Plane → ℝ) (κ⁻¹ • z),
      LTFixedRank.comp_smul_mem (inv_ne_zero hκ.ne') φ.2⟩, fun _ => rfl⟩
  have hψφ : ∀ y, (ψ : Plane → ℝ) (κ • y) = (φ : Plane → ℝ) y := fun y => by
    rw [hψ, smul_smul, inv_mul_cancel₀ hκ.ne', one_smul]
  have hdil : dilH1 κ (ofTest ψ) = ofTest φ := by
    rw [dilH1_ofTest hκ]
    exact congrArg ofTest (Subtype.ext (funext hψφ))
  have hsupp : tsupport (ψ : Plane → ℝ) ⊆ κ • U := by
    intro z hz
    have hcomp : (ψ : Plane → ℝ) = (φ : Plane → ℝ) ∘ fun z => κ⁻¹ • z := funext hψ
    rw [hcomp] at hz
    have h1 : κ⁻¹ • z ∈ tsupport (φ : Plane → ℝ) :=
      tsupport_comp_subset_preimage (φ : Plane → ℝ) (continuous_const_smul κ⁻¹) hz
    have h2 := Set.smul_mem_smul_set (a := κ) (hφ h1)
    rwa [smul_smul, mul_inv_cancel₀ hκ.ne', one_smul] at h2
  calc innerU (κ * k) (dilH1 κ u) (ofTest φ)
      = innerU (κ * k) (dilH1 κ u) (dilH1 κ (ofTest ψ)) := by rw [hdil]
    _ = innerU k u (ofTest ψ) := innerU_dilH1 hκ k u (ofTest ψ)
    _ = ∫ y, src y * (ψ : Plane → ℝ) y := hu ψ hsupp
    _ = ∫ y, κ ^ 2 * src (κ • y) * (φ : Plane → ℝ) y := by
        have h := LTFixedRank.integral_smul_comp_eq hκ fun z => src z * (ψ : Plane → ℝ) z
        simp only [hψφ] at h
        have e : (fun y => κ ^ 2 * src (κ • y) * (φ : Plane → ℝ) y) =
            fun y => κ ^ 2 * (src (κ • y) * (φ : Plane → ℝ) y) :=
          funext fun y => mul_assoc _ _ _
        rw [e, integral_const_mul, h, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-! ### Residual fields -/

/-- `G_k s` depends only on the class of `s`. -/
theorem srcPot_ae_congr {k : ℝ} {s s' : Plane → ℝ} (h : s =ᵐ[volume] s') (y : Plane) :
    srcPot k s y = srcPot k s' y := by
  unfold srcPot
  refine integral_congr_ae ?_
  filter_upwards [h] with z hz
  rw [hz]

/-- The physical residual field of the source `κ f(κ ·)` at `k = κe^x` is the band residual
field at `κ ·`: `G_{κe^x}(√R · κ f(κ ·)) = (G_{e^x}(√R_κ f))(κ ·)` a.e., `R_κ = κ⁻²R(κ⁻¹ ·)`. -/
theorem srcPot_dil_ae (hκ : 0 < κ) {R : Plane → ℝ} (hRm : Measurable R)
    (hRb : ∃ B, ∀ y, R y ≤ B) (x : ℝ) (F : L2) :
    srcPot (κ * Real.exp x) (fun z => Real.sqrt (R z) * (κ • dilL2 κ F : L2) z) =ᵐ[volume]
      dilL2 κ (resolventL x (mulSqrt (Config.bandScale κ R) F)) := by
  obtain ⟨s, hs⟩ : ∃ s : Plane → ℝ, s = fun z => Real.sqrt (Config.bandScale κ R z) * F z :=
    ⟨_, rfl⟩
  have hbm : Measurable (Config.bandScale κ R) :=
    measurable_const.mul (hRm.comp (measurable_const_smul κ⁻¹))
  have hbb : ∃ B, ∀ y, Config.bandScale κ R y ≤ B := by
    obtain ⟨B, hB⟩ := hRb
    exact ⟨(κ ^ 2)⁻¹ * B, fun y => mul_le_mul_of_nonneg_left (hB _) (by positivity)⟩
  have h1 : (fun z => Real.sqrt (R z) * (κ • dilL2 κ F : L2) z) =ᵐ[volume]
      fun z => κ ^ 2 * s (κ • z) := by
    filter_upwards [Lp.coeFn_smul κ (dilL2 κ F), coeFn_dilL2 hκ F] with z hz1 hz2
    rw [hz1, Pi.smul_apply, hz2, smul_eq_mul, hs]
    simp only [Config.bandScale, smul_smul, inv_mul_cancel₀ hκ.ne', one_smul]
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (κ ^ 2)⁻¹), Real.sqrt_inv, Real.sqrt_sq hκ.le]
    field_simp
  have h3 : (mulSqrt (Config.bandScale κ R) F : Plane → ℝ) =ᵐ[volume] s := by
    rw [hs]
    exact coeFn_mulSqrt hbm hbb F
  have h4 : (resolventL x (mulSqrt (Config.bandScale κ R) F) : Plane → ℝ) =ᵐ[volume]
      srcPot (Real.exp x) s := by
    filter_upwards [coeFn_resolvent_zero (Real.exp_pos x) (mulSqrt (Config.bandScale κ R) F)]
      with y hy
    exact hy.trans (srcPot_ae_congr h3 y)
  filter_upwards [coeFn_dilL2 hκ (resolventL x (mulSqrt (Config.bandScale κ R) F)),
    (quasiMeasurePreserving_const_smul hκ.ne').ae h4] with y hy1 hy2
  rw [hy1, hy2, srcPot_ae_congr h1 y, srcPot_dilate hκ]

theorem toL2_add_ae (hκ : 0 < κ) (h : H1) (U : L2) {up : Plane → ℝ}
    (hup : up =ᵐ[volume] dilL2 κ U) :
    (fun y => toL2 (dilH1 κ h) y + up y) =ᵐ[volume] dilL2 κ (toL2 h + U) := by
  rw [toL2_dilH1 hκ, map_add (dilL2 κ) (toL2 h) U]
  filter_upwards [hup, Lp.coeFn_add (dilL2 κ (toL2 h)) (dilL2 κ U)] with y h1 h2
  rw [h1, h2, Pi.add_apply]

theorem integral_mul_sq_add_dil (hκ : 0 < κ) (P : Plane → ℝ) (h : H1) (U : L2)
    {up : Plane → ℝ} (hup : up =ᵐ[volume] dilL2 κ U) :
    ∫ y, P y * (toL2 (dilH1 κ h) y + up y) ^ 2 =
      ∫ y, Config.bandScale κ P y * (toL2 h y + U y) ^ 2 := by
  calc ∫ y, P y * (toL2 (dilH1 κ h) y + up y) ^ 2
      = ∫ y, P y * dilL2 κ (toL2 h + U) y ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [toL2_add_ae hκ h U hup] with y hy
        rw [hy]
    _ = ∫ y, Config.bandScale κ P y * (toL2 h + U : L2) y ^ 2 := integral_mul_sq_dilL2 hκ P _
    _ = ∫ y, Config.bandScale κ P y * (toL2 h y + U y) ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add (toL2 h) U] with y hy
        rw [hy, Pi.add_apply]

theorem integral_add_mul_dil (hκ : 0 < κ) (P : Plane → ℝ) (h : H1) (U : L2)
    {up : Plane → ℝ} (hup : up =ᵐ[volume] dilL2 κ U) :
    ∫ y, (toL2 (dilH1 κ h) y + up y) * P y =
      ∫ y, (toL2 h y + U y) * Config.bandScale κ P y := by
  calc ∫ y, (toL2 (dilH1 κ h) y + up y) * P y
      = ∫ y, dilL2 κ (toL2 h + U) y * P y := by
        refine integral_congr_ae ?_
        filter_upwards [toL2_add_ae hκ h U hup] with y hy
        rw [hy]
    _ = ∫ y, (toL2 h + U : L2) y * Config.bandScale κ P y := integral_dilL2_mul hκ P _
    _ = ∫ y, (toL2 h y + U y) * Config.bandScale κ P y := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add (toL2 h) U] with y hy
        rw [hy, Pi.add_apply]

/-- `∫ P (κ f(κ ·))² = ∫ P(κ⁻¹ ·) f²`. -/
theorem integral_mul_sq_smul_dilL2 (hκ : 0 < κ) (P : Plane → ℝ) (F : L2) :
    ∫ y, P y * (κ • dilL2 κ F : L2) y ^ 2 = ∫ y, P (κ⁻¹ • y) * F y ^ 2 := by
  calc ∫ y, P y * (κ • dilL2 κ F : L2) y ^ 2
      = ∫ y, κ ^ 2 * (P y * dilL2 κ F y ^ 2) := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul κ (dilL2 κ F)] with y hy
        rw [hy, Pi.smul_apply, smul_eq_mul]
        ring
    _ = κ ^ 2 * ∫ y, Config.bandScale κ P y * F y ^ 2 := by
        rw [integral_const_mul, integral_mul_sq_dilL2 hκ]
    _ = ∫ y, P (κ⁻¹ • y) * F y ^ 2 := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [Config.bandScale]
        field_simp

theorem integral_bandScale_mul_sq (hκ : 0 < κ) (P : Plane → ℝ) (U : L2) {up : Plane → ℝ}
    (hup : up =ᵐ[volume] dilL2 κ U) :
    ∫ y, Config.bandScale κ P y * U y ^ 2 = ∫ y, P y * up y ^ 2 := by
  rw [← integral_mul_sq_dilL2 hκ]
  refine integral_congr_ae ?_
  filter_upwards [hup] with y hy
  rw [hy]

/-! ### The band forms from the physical forms -/

section Bands

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
theorem Ub_eq_smul (S : BandSites ι) (hκ : 0 < S.κ) :
    S.Ub = S.κ • siteDisks S.fast S.x S.pl 1 :=
  siteDisks_smul hκ S.fast S.x S.pl 1

omit [Fintype ι] in
theorem Ωl_zero_eq (S : BandSites ι) :
    S.Ωl 0 = siteDisks S.fast (fun i => S.κ • S.x i) (fun i => S.pl i / S.κ) 20 := by
  show siteDisks S.fast (fun i => S.κ • S.x i) (fun i => S.pl i / S.κ)
    (10 * (((0 : ℕ) : ℝ) + 2)) = _
  norm_num

omit [Fintype ι] in
/-- (variance) in band units from its physical form in the band `κ`: the band source `s` and
the band fields `u, v` correspond to the physical source `κ² s(κ ·)` and fields `u(κ ·)`,
`v(κ ·)` at the momentum `κk` (lines 1250–1258). -/
theorem varianceB_of (S : BandSites ι) (hκ : 0 < S.κ) {k ε a : ℝ}
    (h : ∀ (src : Plane → ℝ) (cc : ι → ℝ), Measurable src →
      (∀ y ∈ siteDisks S.fast S.x S.pl 1, |src y| ≤ S.κ ^ 2 * Real.exp (-(1 / (3 * S.g))) *
        ∑ i ∈ S.active, |cc i| * Real.exp (-(100 * S.κ * dist y (S.x i)))) →
      ∀ u v : H1, (∀ φ : LTSmallExp.testFunctions,
          tsupport (φ : Plane → ℝ) ⊆ siteDisks S.fast S.x S.pl 1 →
          innerU (S.κ * k) u (ofTest φ) = ∫ y, src y * (φ : Plane → ℝ) y) →
        S.g * ∑ j ∈ S.fast, coreVar (dens (S.C j)) (toL2 (u - v)) ≤
          ε * ‖grad v‖ ^ 2 + a * ((∫ y in siteDisks S.fast S.x S.pl 20,
              ‖(grad u : Plane → Plane) y‖ ^ 2) +
            ∑ j ∈ S.fast, coreMean (dens (S.C j)) (u - v) ^ 2 +
            ∑ i ∈ S.active, cc i ^ 2 * S.κ ^ 2 * ∫ y in siteDisks S.fast S.x S.pl 20,
              Real.exp (-(80 * S.κ * dist y (S.x i))))) :
    S.VarianceB k ε a := by
  intro src cc hsrc hbound u v hweak
  have hUb := Ub_eq_smul S hκ
  have hb' : ∀ y ∈ siteDisks S.fast S.x S.pl 1, |S.κ ^ 2 * src (S.κ • y)| ≤
      S.κ ^ 2 * Real.exp (-(1 / (3 * S.g))) *
        ∑ i ∈ S.active, |cc i| * Real.exp (-(100 * S.κ * dist y (S.x i))) := by
    intro y hy
    have hy' : S.κ • y ∈ S.Ub := by
      rw [hUb]
      exact Set.smul_mem_smul_set hy
    have hb := hbound _ hy'
    have e : ∀ i, Real.exp (-(100 * dist (S.κ • y) (S.xb i))) =
        Real.exp (-(100 * S.κ * dist y (S.x i))) := fun i => by
      rw [BandSites.xb, dist_smul₀, Real.norm_of_nonneg hκ.le, mul_assoc]
    simp only [e] at hb
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ S.κ ^ 2), mul_assoc]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  rw [hUb] at hweak
  have key := h (fun y => S.κ ^ 2 * src (S.κ • y)) cc
    (measurable_const.mul (hsrc.comp (measurable_const_smul S.κ))) hb'
    (dilH1 S.κ u) (dilH1 S.κ v) (weak_dilH1 hκ hweak)
  rw [← map_sub (dilH1 S.κ) u v, toL2_dilH1 hκ, norm_grad_dilH1 hκ,
    setIntegral_grad_dilH1_siteDisks hκ] at key
  simp only [coreVar_dilL2 hκ, coreMean_dilH1 hκ] at key
  have e1 : ∀ i, cc i ^ 2 * S.κ ^ 2 * ∫ y in siteDisks S.fast S.x S.pl 20,
      Real.exp (-(80 * S.κ * dist y (S.x i))) = cc i ^ 2 * S.srcErr i := fun i => by
    rw [mul_assoc, setIntegral_exp_dist_smul hκ, ← siteDisks_smul hκ, ← Ωl_zero_eq S]
    rfl
  rw [Finset.sum_congr rfl fun i _ => e1 i, ← Ωl_zero_eq S] at key
  exact key

omit [Fintype ι] in
/-- (tails) in band units from its physical form in the band `κ`, applied to `w(κ ·)`. -/
theorem tailsB_of (S : BandSites ι) (hκ : 0 < S.κ) {a : ℝ}
    (h : ∀ w : H1, ∑ j ∈ S.fast, ∫ y, S.σ j y * toL2 w y ^ 2 ≤
      a * (∑ j ∈ S.fast, coreMean (dens (S.C j)) w ^ 2 +
        ∑' l : ℕ, Real.exp (-(9000 * l)) *
          ∫ y in siteDisks S.fast S.x S.pl (10 * (l + 2)), ‖(grad w : Plane → Plane) y‖ ^ 2)) :
    S.TailsB a := by
  intro w
  have key := h (dilH1 S.κ w)
  simp only [toL2_dilH1 hκ, integral_mul_sq_dilL2 hκ, coreMean_dilH1 hκ,
    setIntegral_grad_dilH1_siteDisks hκ] at key
  exact key

/-- (very) in band units from its physical form in the band `κ` at `k = κe^x`, for the source
`κ f_R(κ ·)` and the field `h(κ ·)`, when the weights `θ, Z` of the band are the dilations of
the physical weights `θ_*`, `Z_*`. -/
theorem veryB_of (S : BandSites ι) (hκ : 0 < S.κ) (hRm : Measurable S.R)
    (hRb : ∃ B, ∀ y, S.R y ≤ B) {x b : ℝ} {θp Zp : Plane → ℝ}
    (hθ : S.ext.θ = fun y => θp (S.κ⁻¹ • y)) (hZ : S.ext.Z = Config.bandScale S.κ Zp)
    (h : ∀ (F : L2) (h₀ : H1),
      Integrable (fun y => srcPot (S.κ * Real.exp x)
        (fun z => Real.sqrt (S.R z) * (S.κ • dilL2 S.κ F : L2) z) y ^ 2) →
      ∑ j ∈ S.veryFast, ∫ y, S.Din j y * (toL2 (dilH1 S.κ h₀) y + srcPot (S.κ * Real.exp x)
          (fun z => Real.sqrt (S.R z) * (S.κ • dilL2 S.κ F : L2) z) y) ^ 2 ≤
        b * ((∫ y in siteDisks S.veryFast S.x S.pl (30 * Scales.K S.g),
            ‖(grad (dilH1 S.κ h₀) : Plane → Plane) y‖ ^ 2) +
          ∑ j ∈ S.fast, (∫ y, (toL2 (dilH1 S.κ h₀) y + srcPot (S.κ * Real.exp x)
            (fun z => Real.sqrt (S.R z) * (S.κ • dilL2 S.κ F : L2) z) y) * dens (S.C j) y) ^ 2) +
        S.g * (∫ y, θp y * (S.κ • dilL2 S.κ F : L2) y ^ 2) +
        (1 / 4) * ∫ y, Zp y * srcPot (S.κ * Real.exp x)
          (fun z => Real.sqrt (S.R z) * (S.κ • dilL2 S.κ F : L2) z) y ^ 2) :
    S.VeryB x b := by
  intro f h₀
  obtain ⟨F, hF⟩ : ∃ F, F = BandSrc.pR f := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = S.resU x f := ⟨_, rfl⟩
  obtain ⟨up, hupd⟩ : ∃ up, up = srcPot (S.κ * Real.exp x)
      (fun z => Real.sqrt (S.R z) * (S.κ • dilL2 S.κ F : L2) z) := ⟨_, rfl⟩
  have hup : up =ᵐ[volume] dilL2 S.κ U := by
    rw [hupd, hU, hF]
    exact srcPot_dil_ae hκ hRm hRb x _
  have hint : Integrable fun y => up y ^ 2 :=
    (Lp.memLp (dilL2 S.κ U)).integrable_sq.congr (hup.mono fun y hy => by simp only [hy])
  have key := h F h₀ (by rw [← hupd]; exact hint)
  rw [← hupd] at key
  rw [← hU, ← hF]
  have e1 : ∑ j ∈ S.veryFast, ∫ y, S.bs (S.Din j) y * (toL2 h₀ y + U y) ^ 2 =
      ∑ j ∈ S.veryFast, ∫ y, S.Din j y * (toL2 (dilH1 S.κ h₀) y + up y) ^ 2 :=
    Finset.sum_congr rfl fun j _ => (integral_mul_sq_add_dil hκ (S.Din j) h₀ U hup).symm
  have e2 : ∫ y in S.Ωs, ‖(grad h₀ : Plane → Plane) y‖ ^ 2 =
      ∫ y in siteDisks S.veryFast S.x S.pl (30 * Scales.K S.g),
        ‖(grad (dilH1 S.κ h₀) : Plane → Plane) y‖ ^ 2 :=
    (setIntegral_grad_dilH1_siteDisks hκ S.veryFast S.x S.pl _ h₀).symm
  have e3 : ∑ j ∈ S.fast, (∫ y, (toL2 h₀ y + U y) * dens (S.bs (S.C j)) y) ^ 2 =
      ∑ j ∈ S.fast, (∫ y, (toL2 (dilH1 S.κ h₀) y + up y) * dens (S.C j) y) ^ 2 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    show (∫ y, (toL2 h₀ y + U y) * dens (Config.bandScale S.κ (S.C j)) y) ^ 2 = _
    rw [dens_bandScale hκ, integral_add_mul_dil hκ _ h₀ U hup]
  have e4 : ∫ y, S.ext.θ y * F y ^ 2 = ∫ y, θp y * (S.κ • dilL2 S.κ F : L2) y ^ 2 := by
    rw [integral_mul_sq_smul_dilL2 hκ, hθ]
  have e5 : ∫ y, S.ext.Z y * U y ^ 2 = ∫ y, Zp y * up y ^ 2 := by
    rw [hZ, integral_bandScale_mul_sq hκ Zp U hup]
  rw [e1, e2, e3, e4, e5]
  exact key

end Bands

/-! ### Absorption of the remainders of (very) -/

section Absorb

variable {ι : Type*} [Fintype ι]

/-- For small `g`, `C g^{-C} δ^{1/p} ≤ g δ^{1/8}` (`p = 1 + g`, `δ = e^{-c₀K}`). -/
theorem eventually_absorb {C c₀ : ℝ} (hC : 0 < C) (hc₀ : 0 < c₀) :
    ∀ᶠ g in 𝓝[>] 0, C * g ^ (-C) * Scales.δ c₀ g ^ (1 / LTFixedRank.Exps.p g) ≤
      g * Scales.δ c₀ g ^ (1 / 8 : ℝ) := by
  filter_upwards [eventually_le_of_tendsto (tendsto_rpow_mul_exp_neg_rpow (-C - 1)
      (by norm_num : (0 : ℝ) < 39 / 1000) (by positivity : 0 < 3 * c₀ / 8)) (inv_pos.2 hC),
    Ioo_mem_nhdsGT one_pos] with g hg hg01
  obtain ⟨hg0, hg1⟩ := hg01
  have hK : Scales.K g = g ^ (-(39 / 1000 : ℝ)) := rfl
  have hKpos : 0 < Scales.K g := Scales.K_pos hg0
  have hp : (1 : ℝ) / 2 ≤ 1 / LTFixedRank.Exps.p g := by
    show (1 : ℝ) / 2 ≤ 1 / (1 + g)
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith
  have e1 : Scales.δ c₀ g ^ (1 / LTFixedRank.Exps.p g) ≤ Real.exp (-(c₀ * Scales.K g / 2)) := by
    rw [Scales.δ, ← Real.exp_mul]
    apply Real.exp_le_exp.2
    have : 0 < c₀ * Scales.K g := mul_pos hc₀ hKpos
    nlinarith
  have e2 : Scales.δ c₀ g ^ (1 / 8 : ℝ) = Real.exp (-(c₀ * Scales.K g / 8)) := by
    rw [Scales.δ, ← Real.exp_mul]
    congr 1
    ring
  have e3 : g ^ (-C) = g * g ^ (-C - 1) := by
    conv_lhs => rw [show -C = 1 + (-C - 1) by ring]
    rw [Real.rpow_add hg0, Real.rpow_one]
  have e4 : Real.exp (-(c₀ * Scales.K g / 2)) =
      Real.exp (-(c₀ * Scales.K g / 8)) * Real.exp (-(3 * c₀ / 8 * Scales.K g)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← hK] at hg
  have hpos : 0 < g * Real.exp (-(c₀ * Scales.K g / 8)) := mul_pos hg0 (Real.exp_pos _)
  have hC' : C * (g ^ (-C - 1) * Real.exp (-(3 * c₀ / 8 * Scales.K g))) ≤ 1 := by
    calc C * (g ^ (-C - 1) * Real.exp (-(3 * c₀ / 8 * Scales.K g))) ≤ C * C⁻¹ :=
          mul_le_mul_of_nonneg_left hg hC.le
      _ = 1 := mul_inv_cancel₀ hC.ne'
  calc C * g ^ (-C) * Scales.δ c₀ g ^ (1 / LTFixedRank.Exps.p g)
      ≤ C * g ^ (-C) * Real.exp (-(c₀ * Scales.K g / 2)) :=
        mul_le_mul_of_nonneg_left e1 (mul_pos hC (Real.rpow_pos_of_pos hg0 _)).le
    _ = g * Real.exp (-(c₀ * Scales.K g / 8)) *
          (C * (g ^ (-C - 1) * Real.exp (-(3 * c₀ / 8 * Scales.K g)))) := by
        rw [e3, e4]
        ring
    _ ≤ g * Real.exp (-(c₀ * Scales.K g / 8)) * 1 := mul_le_mul_of_nonneg_left hC' hpos.le
    _ = g * Scales.δ c₀ g ^ (1 / 8 : ℝ) := by rw [e2, mul_one]

/-- The `δ`-term of (very) is absorbed into `g∫θ f²`: `Σ_j ∫_{V_j} w_j f² = ∫ W_R f²` and
`δ^{1/8} W_R ≤ θ`. -/
theorem resWeight_absorb (cfg : Config ι) {g c β ν c₀ C : ℝ} (hb : cfg.Basic g)
    (hh : cfg.Hyp g c β ν c₀) (hg0 : 0 < g) (hg1 : g ≤ 1)
    (hsm : C * g ^ (-C) * Scales.δ c₀ g ^ (1 / LTFixedRank.Exps.p g) ≤
      g * Scales.δ c₀ g ^ (1 / 8 : ℝ)) (f : L2) :
    C * g ^ (-C) * Scales.δ c₀ g ^ (1 / LTFixedRank.Exps.p g) * ∑ j, cfg.resWeight g f j ≤
      g * ∫ y, cfg.θ g c₀ y * f y ^ 2 := by
  have hf2 : Integrable fun y => f y ^ 2 := (Lp.memLp f).integrable_sq
  have hint : ∀ j ∈ (Finset.univ : Finset ι), Integrable fun y =>
      (cfg.Vd j).indicator (fun y => wgt g (cfg.t j) (cfg.R g y)) y * f y ^ 2 := by
    intro j _
    refine hf2.bdd_mul (c := 1)
      (((measurable_wgt g _).comp (cfg.measurable_R g hb)).indicator
        measurableSet_ball).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ cfg.Vd j
    · rw [indicator_of_mem hy, Real.norm_of_nonneg (wgt_nonneg _ _ _)]
      exact wgt_le_one hg0.le _ _
    · rw [indicator_of_notMem hy, norm_zero]
      exact zero_le_one
  have hsum : ∑ j, cfg.resWeight g f j = ∫ y, cfg.WR g y * f y ^ 2 := by
    calc ∑ j, cfg.resWeight g f j
        = ∑ j, ∫ y, (cfg.Vd j).indicator (fun y => wgt g (cfg.t j) (cfg.R g y)) y *
            f y ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Config.resWeight, ← integral_indicator (s := cfg.Vd j) measurableSet_ball]
          exact integral_congr_ae (Eventually.of_forall fun y => indicator_mul_left _ _ _)
      _ = ∫ y, ∑ j, (cfg.Vd j).indicator (fun y => wgt g (cfg.t j) (cfg.R g y)) y *
            f y ^ 2 := (integral_finsetSum _ hint).symm
      _ = ∫ y, cfg.WR g y * f y ^ 2 := by
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          simp only [Config.WR, Finset.sum_mul]
  have hδ : 0 ≤ Scales.δ c₀ g ^ (1 / 8 : ℝ) := Real.rpow_nonneg (Real.exp_pos _).le _
  have hθint : Integrable fun y => cfg.θ g c₀ y * f y ^ 2 :=
    hf2.bdd_mul (cfg.measurable_θ hb c₀).aestronglyMeasurable (Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (cfg.θ_nonneg c₀ y)]
      exact cfg.θ_le hg0 hg1 hb hh y)
  have hWθ : Scales.δ c₀ g ^ (1 / 8 : ℝ) * ∫ y, cfg.WR g y * f y ^ 2 ≤
      ∫ y, cfg.θ g c₀ y * f y ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun y => ?_) hθint
      (Eventually.of_forall fun y => ?_)
    · exact mul_nonneg hδ (mul_nonneg (cfg.WR_nonneg g y) (sq_nonneg _))
    · have hi : (0 : ℝ) ≤ if 0 < cfg.R g y ∧ 2 * cfg.R g y ^ g < cfg.V y ^ g then 1 else 0 := by
        split_ifs <;> norm_num
      have hτ : 0 ≤ Scales.τ g := (Real.exp_pos _).le
      have hle : Scales.δ c₀ g ^ (1 / 8 : ℝ) * cfg.WR g y ≤ cfg.θ g c₀ y := by
        rw [Config.θ, mul_add]
        linarith [mul_nonneg hδ hi]
      calc Scales.δ c₀ g ^ (1 / 8 : ℝ) * (cfg.WR g y * f y ^ 2)
          = (Scales.δ c₀ g ^ (1 / 8 : ℝ) * cfg.WR g y) * f y ^ 2 := by ring
        _ ≤ cfg.θ g c₀ y * f y ^ 2 := mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  have hR0 : 0 ≤ ∑ j, cfg.resWeight g f j := by
    rw [hsum]
    exact integral_nonneg fun y => mul_nonneg (cfg.WR_nonneg g y) (sq_nonneg _)
  calc C * g ^ (-C) * Scales.δ c₀ g ^ (1 / LTFixedRank.Exps.p g) * ∑ j, cfg.resWeight g f j
      ≤ g * Scales.δ c₀ g ^ (1 / 8 : ℝ) * ∑ j, cfg.resWeight g f j :=
        mul_le_mul_of_nonneg_right hsm hR0
    _ = g * (Scales.δ c₀ g ^ (1 / 8 : ℝ) * ∫ y, cfg.WR g y * f y ^ 2) := by
        rw [hsum]
        ring
    _ ≤ g * ∫ y, cfg.θ g c₀ y * f y ^ 2 := mul_le_mul_of_nonneg_left hWθ hg0.le

omit [Fintype ι] in
theorem integral_indicator_const_mul {s : Set Plane} (hs : MeasurableSet s) (a : ℝ)
    (v : Plane → ℝ) : ∫ y, s.indicator (fun _ => a) y * v y = a * ∫ y in s, v y := by
  rw [← integral_const_mul, ← integral_indicator hs]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ s
  · simp [indicator_of_mem hy]
  · simp [indicator_of_notMem hy]

omit [Fintype ι] in
theorem integrable_indicator_const_mul {s : Set Plane} (hs : MeasurableSet s) (a : ℝ)
    {v : Plane → ℝ} (hv : Integrable v) :
    Integrable fun y => s.indicator (fun _ => a) y * v y := by
  have e : (fun y => s.indicator (fun _ => a) y * v y) = s.indicator fun y => a * v y := by
    funext y
    by_cases hy : y ∈ s
    · simp [indicator_of_mem hy]
    · simp [indicator_of_notMem hy]
  rw [e]
  exact (hv.const_mul a).indicator hs

/-- The aperture means of (very) are absorbed into `¼∫Z u²`: `Z_j ≥ C_Z (K/L_j)² m'_j 1_{V_j}/|V_j|`
with `|V_j| = π(L_j/t_j)²` and `C_Z ≥ 4C_very`, for any family `F` of sites containing the very
fast sites. -/
theorem apMean_absorb (cfg : Config ι) {g c β ν c₀ CZ Cv κ : ℝ} (hb : cfg.Basic g)
    (hh : cfg.Hyp g c β ν c₀) (hc : 0 < c) (hg0 : 0 < g) (hCv : 0 < Cv) (hCZ : 4 * Cv ≤ CZ)
    (F : Finset ι) (hF : ∀ j ∈ cfg.veryFast g κ, j ∈ F) {u : Plane → ℝ}
    (hu : Integrable fun y => u y ^ 2) :
    Cv * ∑ j ∈ cfg.veryFast g κ, (Scales.K g / cfg.aper j) ^ 2 * cfg.mp g j * cfg.apMeanSq j u ≤
      (1 / 4) * ∫ y, (∑ j ∈ F, cfg.Zj g CZ j y) * u y ^ 2 := by
  have hCZ0 : 0 ≤ CZ := by linarith
  have hL : ∀ j, 0 < cfg.aper j := fun j =>
    lt_of_lt_of_le (mul_pos hc (Scales.J_pos hg0)) (hh.aper_ge j)
  have hZj : ∀ j, ∃ A, 0 ≤ A ∧ ∫ y, cfg.Zj g CZ j y * u y ^ 2 =
      (CZ * (Scales.K g / cfg.aper j) ^ 2 * cfg.mp g j / (Real.pi * (cfg.aper j / cfg.t j) ^ 2) +
        A) * ∫ y in cfg.Vd j, u y ^ 2 := fun j =>
    ⟨_, by split_ifs <;> positivity,
      integral_indicator_const_mul (s := cfg.Vd j) measurableSet_ball _ _⟩
  have hZint : ∀ j, Integrable fun y => cfg.Zj g CZ j y * u y ^ 2 := fun j =>
    integrable_indicator_const_mul (s := cfg.Vd j) measurableSet_ball _ hu
  have hterm : ∀ j, Cv * ((Scales.K g / cfg.aper j) ^ 2 * cfg.mp g j * cfg.apMeanSq j u) ≤
      (1 / 4) * ∫ y, cfg.Zj g CZ j y * u y ^ 2 := fun j => by
    obtain ⟨A, hA, hZ⟩ := hZj j
    have hI : 0 ≤ ∫ y in cfg.Vd j, u y ^ 2 :=
      setIntegral_nonneg measurableSet_ball fun y _ => sq_nonneg _
    have hap : cfg.apMeanSq j u =
        (Real.pi * (cfg.aper j / cfg.t j) ^ 2)⁻¹ * ∫ y in cfg.Vd j, u y ^ 2 := by
      rw [Config.apMeanSq, setAverage_eq, measureReal_def, Config.Vd,
        volume_ball_toReal _ (div_pos (hL j) (hb.t_pos j)).le, smul_eq_mul]
    obtain ⟨X, hXdef⟩ : ∃ X, X = (Scales.K g / cfg.aper j) ^ 2 * cfg.mp g j *
        (Real.pi * (cfg.aper j / cfg.t j) ^ 2)⁻¹ * ∫ y in cfg.Vd j, u y ^ 2 := ⟨_, rfl⟩
    have hX : 0 ≤ X := by
      rw [hXdef]
      exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (cfg.mp_nonneg j))
        (inv_nonneg.2 (by positivity))) hI
    have h1 : Cv * X ≤ CZ / 4 * X := mul_le_mul_of_nonneg_right (by linarith) hX
    have h2 : 0 ≤ A * ∫ y in cfg.Vd j, u y ^ 2 := mul_nonneg hA hI
    rw [hZ, hap]
    calc Cv * ((Scales.K g / cfg.aper j) ^ 2 * cfg.mp g j *
          ((Real.pi * (cfg.aper j / cfg.t j) ^ 2)⁻¹ * ∫ y in cfg.Vd j, u y ^ 2)) = Cv * X := by
          rw [hXdef]
          ring
      _ ≤ CZ / 4 * X + 1 / 4 * (A * ∫ y in cfg.Vd j, u y ^ 2) := by linarith
      _ = 1 / 4 * ((CZ * (Scales.K g / cfg.aper j) ^ 2 * cfg.mp g j /
          (Real.pi * (cfg.aper j / cfg.t j) ^ 2) + A) * ∫ y in cfg.Vd j, u y ^ 2) := by
          rw [hXdef]
          ring
  have hsplit : ∫ y, (∑ j ∈ F, cfg.Zj g CZ j y) * u y ^ 2 =
      ∑ j ∈ F, ∫ y, cfg.Zj g CZ j y * u y ^ 2 := by
    calc ∫ y, (∑ j ∈ F, cfg.Zj g CZ j y) * u y ^ 2
        = ∫ y, ∑ j ∈ F, cfg.Zj g CZ j y * u y ^ 2 :=
          integral_congr_ae (Eventually.of_forall fun y => Finset.sum_mul _ _ _)
      _ = ∑ j ∈ F, ∫ y, cfg.Zj g CZ j y * u y ^ 2 := integral_finsetSum F fun j _ => hZint j
  calc Cv * ∑ j ∈ cfg.veryFast g κ,
        (Scales.K g / cfg.aper j) ^ 2 * cfg.mp g j * cfg.apMeanSq j u
      = ∑ j ∈ cfg.veryFast g κ,
          Cv * ((Scales.K g / cfg.aper j) ^ 2 * cfg.mp g j * cfg.apMeanSq j u) :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ j ∈ cfg.veryFast g κ, (1 / 4) * ∫ y, cfg.Zj g CZ j y * u y ^ 2 :=
        Finset.sum_le_sum fun j _ => hterm j
    _ ≤ ∑ j ∈ F, (1 / 4) * ∫ y, cfg.Zj g CZ j y * u y ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hF fun j _ _ => mul_nonneg (by norm_num)
          (integral_nonneg fun y => mul_nonneg (cfg.Zj_nonneg hCZ0 j y) (sq_nonneg _))
    _ = (1 / 4) * ∫ y, (∑ j ∈ F, cfg.Zj g CZ j y) * u y ^ 2 := by
        rw [hsplit, Finset.mul_sum]

end Absorb

end Squares.Transport

open Squares.Transport in
/-- **(variance)** in band units (lines 1250–1258): `variance` at the physical momentum
`κe^x ≥ κ/2`, transported by `y ↦ κy`. -/
theorem Config.varianceB : Config.VarianceBStatement := by
  intro c β hc hβ ε hε
  obtain ⟨ν₀, hν₀, c', hc', hev⟩ := LTSmallExp.Comparison.variance c β hc hβ ε hε
  refine ⟨ν₀, hν₀, c', hc', ?_⟩
  filter_upwards [hev] with g hg
  intro ν c₀ hν hνν₀ ι _ cfg hb hh CZ n x hx
  have hκ : 0 < bandMom g n := Real.exp_pos _
  have hex : (2 : ℝ)⁻¹ ≤ Real.exp x := by
    have := Real.exp_le_exp.2 hx
    rwa [Real.exp_neg, Real.exp_log two_pos] at this
  have hk : bandMom g n / 2 ≤ bandMom g n * Real.exp x := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hex hκ.le
  refine varianceB_of (cfg.bandSites g c₀ CZ β n) hκ ?_
  intro src cc hsrc hbound u v hweak
  exact hg ν c₀ hν hνν₀ ι cfg hb hh (bandMom g n) (bandMom g n * Real.exp x) hκ hk src cc hsrc
    hbound u v hweak

open Squares.Transport in
/-- **(tails)** in band units (lines 1250–1256, 1262–1264): `tails` in the band `κ`,
transported by `y ↦ κy`. -/
theorem Config.tailsB : Config.TailsBStatement := by
  intro c β hc hβ
  obtain ⟨c', hc', hev⟩ := LTSmallExp.Comparison.tails c β hc hβ
  refine ⟨c', hc', ?_⟩
  filter_upwards [hev] with g hg
  intro ν c₀ hν hν2 ι _ cfg hb hh CZ n
  have hκ : 0 < bandMom g n := Real.exp_pos _
  exact tailsB_of (cfg.bandSites g c₀ CZ β n) hκ (hg ν c₀ hν hν2 ι cfg hb hh (bandMom g n) hκ)

open Squares.Transport in
/-- **(very)** in band units (lines 1508–1529): `veryFast` at `k = κe^x`, `|x| ≤ d`, for the
source `κ f_R(κ ·)` and the field `h(κ ·)`; the `δ`-term is absorbed into `g∫θ f_R²` and the
aperture means into `¼∫Z_κ u²` (`C_Z ≥ 4C_very`). -/
theorem Config.veryB : Config.VeryBStatement := by
  obtain ⟨Cv, hCv, C, hC, hev⟩ := LTSmallExp.Comparison.veryFast
  refine ⟨Cv, hCv, fun c β ν c₀ hc hβ hν hν2 hc₀ CZ hCZ => ?_⟩
  filter_upwards [hev c β ν c₀ hc hβ hν hν2 hc₀, eventually_absorb hC hc₀,
    Ioo_mem_nhdsGT one_pos] with g hg hsm hg01
  obtain ⟨hg0, hg1⟩ := hg01
  intro ι _ cfg hb hh n x hx
  have hκ : 0 < bandMom g n := Real.exp_pos _
  have hRb : ∃ B, ∀ y, cfg.R g y ≤ B := by
    obtain ⟨B, hB⟩ := hb.V_bdd
    exact ⟨B, fun y => (cfg.R_le_V g hb.V_nonneg y).trans (hB ⟨y, rfl⟩)⟩
  refine veryB_of (cfg.bandSites g c₀ CZ β n) hκ (cfg.measurable_R g hb) hRb
    (θp := cfg.θ g c₀)
    (Zp := fun y => ∑ j ∈ Finset.univ.filter (fun j => g ^ 3 ≤ cfg.pl g j / bandMom g n),
      cfg.Zj g CZ j y) rfl rfl ?_
  intro F h₀ hint
  have hk1 : bandMom g n * Real.exp (-Scales.d₀' g) ≤ bandMom g n * Real.exp x :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (abs_le.1 hx).1) hκ.le
  have hk2 : bandMom g n * Real.exp x ≤ bandMom g n * Real.exp (Scales.d₀' g) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (abs_le.1 hx).2) hκ.le
  have key := hg ι cfg hb hh n _ hk1 hk2 _ (Lp.memLp (bandMom g n • dilL2 (bandMom g n) F))
    (dilH1 (bandMom g n) h₀)
  have hD := resWeight_absorb cfg hb hh hg0 hg1.le hsm (bandMom g n • dilL2 (bandMom g n) F)
  have hF : ∀ j ∈ cfg.veryFast g (bandMom g n),
      j ∈ Finset.univ.filter (fun j => g ^ 3 ≤ cfg.pl g j / bandMom g n) := by
    intro j hj
    simp only [Config.veryFast, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    have hK := Scales.one_lt_K hg0 hg1
    have hg3 : g ^ 3 < 1 := pow_lt_one₀ hg0.le hg1 (by norm_num)
    linarith
  have hA := apMean_absorb cfg (κ := bandMom g n) hb hh hc hg0 hCv hCZ _ hF hint
  exact le_trans key (add_le_add (add_le_add le_rfl hD) hA)

end LTSmallExp.Comparison
