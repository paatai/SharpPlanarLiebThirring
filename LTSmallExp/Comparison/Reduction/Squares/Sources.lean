import LTSmallExp.Comparison.Reduction.Squares.Interface
import LTSmallExp.Comparison.Reduction.Squares.Reduced

/-!
# Completing the squares: the pieces of the main source

The main source splits as `s = s_act + s_R + s_off + s_on + s_M` (line 1546): the active part
`Σ c_i Re(ξ_i μ_i)`, the residual `√R f_R`, the complementary well inputs `h_i` (the neutral part
of an active input, a slow input) off and on the fast unit disks, and the `D_m` part. We also
record the identities `∫C(w − A w)² = m Var w` and `∫ q w² ≤ g Σ (Var w + (A w)²)` for the fast
cores.
-/

open MeasureTheory Set Metric Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L2 H1 toL2 toL2Fun innerU grad testFunctions ofTest)
open AffineApprox Squares

/-! ### Square integrable functions -/

theorem coeFn_toL2Fun_of {F : Plane → ℝ} (hF : MemLp F 2 volume) :
    (toL2Fun F : Plane → ℝ) =ᵐ[volume] F := by
  have : toL2Fun F = hF.toLp F := by simp [LTFixedRank.toL2Fun, hF]
  rw [this]; exact hF.coeFn_toLp

theorem coeFn_toL2CFun_of {F : Plane → ℂ} (hF : MemLp F 2 volume) :
    (toL2CFun F : Plane → ℂ) =ᵐ[volume] F := by
  have : toL2CFun F = hF.toLp F := by simp [toL2CFun, hF]
  rw [this]; exact hF.coeFn_toLp

theorem memLp_two_of_bdd {P : Plane → ℝ} (hPm : Measurable P) (hP0 : ∀ y, 0 ≤ P y)
    (hPb : ∃ B, ∀ y, P y ≤ B) (hPi : Integrable P) : MemLp P 2 volume := by
  obtain ⟨B, hB⟩ := hPb
  rw [memLp_two_iff_integrable_sq hPm.aestronglyMeasurable]
  refine (hPi.const_mul B).mono' (hPm.pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h0 := hP0 y
  have h1 := hB y
  nlinarith

theorem memLp_two_sqrt {P : Plane → ℝ} (hPm : Measurable P) (hP0 : ∀ y, 0 ≤ P y)
    (hPi : Integrable P) : MemLp (fun y => Real.sqrt (P y)) 2 volume := by
  rw [memLp_two_iff_integrable_sq hPm.sqrt.aestronglyMeasurable]
  refine hPi.congr (Filter.Eventually.of_forall fun y => ?_)
  simp only [Real.sq_sqrt (hP0 y)]

theorem memLp_two_dens {P : Plane → ℝ} (hPm : Measurable P) (hP0 : ∀ y, 0 ≤ P y)
    (hPb : ∃ B, ∀ y, P y ≤ B) (hPi : Integrable P) : MemLp (dens P) 2 volume := by
  have h : dens P = fun y => (mass P)⁻¹ * P y := by
    funext y; simp only [dens, div_eq_inv_mul]
  rw [h]
  exact (memLp_two_of_bdd hPm hP0 hPb hPi).const_mul _

theorem bdd_dens {P : Plane → ℝ} (hP0 : ∀ y, 0 ≤ P y) (hPb : ∃ B, ∀ y, P y ≤ B) :
    ∃ B, ∀ y, dens P y ≤ B := by
  obtain ⟨B, hB⟩ := hPb
  refine ⟨max (B / mass P) 0, fun y => ?_⟩
  have hm0 : 0 ≤ mass P := integral_nonneg hP0
  rcases hm0.eq_or_lt with h | h
  · simp [dens, ← h]
  · exact (div_le_div_of_nonneg_right (hB y) h.le).trans (le_max_left _ _)

theorem dens_nonneg {P : Plane → ℝ} (hP0 : ∀ y, 0 ≤ P y) (y : Plane) : 0 ≤ dens P y := by
  rw [dens]
  exact div_nonneg (hP0 y) (integral_nonneg hP0)

/-! ### Multiplication by square roots -/

theorem bddMulL2_sqrt_split {P : Plane → ℝ} (hPm : Measurable P) (hPb : ∃ B, ∀ y, P y ≤ B) {A : Set Plane} (hA : MeasurableSet A) (h : L2) :
    bddMulL2 (fun y => Real.sqrt (P y)) h =
      bddMulL2 (fun y => Real.sqrt (Aᶜ.indicator P y)) h +
        bddMulL2 (fun y => Real.sqrt (A.indicator P y)) h := by
  obtain ⟨B, hB⟩ := hPb
  have hbc : ∃ B, ∀ y, Aᶜ.indicator P y ≤ B :=
    ⟨max B 0, fun y => by
      by_cases hy : y ∈ Aᶜ
      · rw [indicator_of_mem hy]; exact (hB y).trans (le_max_left _ _)
      · rw [indicator_of_notMem hy]; exact le_max_right _ _⟩
  have hba : ∃ B, ∀ y, A.indicator P y ≤ B :=
    ⟨max B 0, fun y => by
      by_cases hy : y ∈ A
      · rw [indicator_of_mem hy]; exact (hB y).trans (le_max_left _ _)
      · rw [indicator_of_notMem hy]; exact le_max_right _ _⟩
  refine Lp.ext ?_
  filter_upwards [coeFn_mulSqrt hPm ⟨B, hB⟩ h, coeFn_mulSqrt (hPm.indicator hA.compl) hbc h,
    coeFn_mulSqrt (hPm.indicator hA) hba h,
    Lp.coeFn_add (bddMulL2 (fun y => Real.sqrt (Aᶜ.indicator P y)) h)
      (bddMulL2 (fun y => Real.sqrt (A.indicator P y)) h)] with y h1 h2 h3 h4
  rw [h4, Pi.add_apply, h1, h2, h3]
  by_cases hy : y ∈ A
  · rw [indicator_of_notMem (Set.notMem_compl_iff.mpr hy), indicator_of_mem hy]; simp
  · rw [indicator_of_mem (show y ∈ Aᶜ from hy), indicator_of_notMem hy]; simp

namespace BandSites

variable {ι : Type*} [Fintype ι] (S : BandSites ι)

/-! ### The active part of the source -/

omit [Fintype ι] in
theorem sum_site {M : Type*} [AddCommMonoid M] (F : ι → M) :
    ∑ k, F (S.site k) = ∑ i ∈ S.active, F i := by
  rw [← Finset.sum_coe_sort S.active]
  exact Equiv.sum_comp S.enum (fun i => F i.1)

omit [Fintype ι] in
theorem Φc_apply (κc : BandConsts) (x : ℝ) (f : BandSrc ι) (k : Fin S.nAct) :
    S.Φc κc x f k = S.actCoef κc x (S.site k) f := rfl

omit [Fintype ι] in
theorem bs_Y (i : ι) (y : Plane) : S.bs (S.Y i) y = S.bs (S.C i) y + S.bs (S.σ i) y := by
  simp only [bs, Config.bandScale, Y, Pi.add_apply, mul_add]

omit [Fintype ι] in
/-- The input `ξ_i√Y_i/m_i` times `√Y_i` is the real part of the active source `ξ_i μ_i`. -/
theorem mulSqrt_actIn (κc : BandConsts) (x : ℝ) (i : ι) (hYm : Measurable (S.bs (S.Y i)))
    (hY0 : ∀ y, 0 ≤ S.bs (S.Y i) y) (hYb : ∃ B, ∀ y, S.bs (S.Y i) y ≤ B)
    (hYi : Integrable (S.bs (S.Y i))) (hξm : Measurable (S.xi κc i x))
    (hξb : ∀ y, ‖S.xi κc i x y‖ ≤ κc.Cξ) :
    mulSqrt (S.bs (S.Y i)) (S.actIn κc x i) = reL2 (S.actSrc κc i x) := by
  set Y := S.bs (S.Y i) with hY
  set m := mass Y with hm
  have hC0 : 0 ≤ κc.Cξ := (norm_nonneg _).trans (hξb 0)
  have hsq := memLp_two_sqrt hYm hY0 hYi
  have hre : Measurable fun y => (S.xi κc i x y).re := Complex.measurable_re.comp hξm
  have h1 : MemLp (fun y => (S.xi κc i x y).re * Real.sqrt (Y y) / m) 2 volume := by
    refine (hsq.const_mul (κc.Cξ / |m|)).of_le
      ((hre.mul hYm.sqrt).div_const m).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_mul, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (div_nonneg hC0 (abs_nonneg m))]
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((Complex.abs_re_le_norm _).trans (hξb y)) (Real.sqrt_nonneg _)) (abs_nonneg m)
  have hd := memLp_two_dens hYm hY0 hYb hYi
  have hdm : Measurable (dens Y) := hYm.div_const _
  have h2 : MemLp (fun y => S.xi κc i x y * ((dens Y y : ℝ) : ℂ)) 2 volume := by
    refine (hd.const_mul κc.Cξ).of_le
      (hξm.mul (Complex.measurable_ofReal.comp hdm)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg hC0]
    exact mul_le_mul_of_nonneg_right (hξb y) (abs_nonneg _)
  refine Lp.ext ?_
  have hb : ∃ B, ∀ y, Y y ≤ B := hYb
  filter_upwards [coeFn_mulSqrt hYm hb (S.actIn κc x i), coeFn_toL2Fun_of h1,
    ElimReal.coeFn_reL2 (S.actSrc κc i x), coeFn_toL2CFun_of h2] with y e1 e2 e3 e4
  have e1' : (mulSqrt Y (S.actIn κc x i) : Plane → ℝ) y =
      Real.sqrt (Y y) * (S.actIn κc x i : Plane → ℝ) y := e1
  rw [e1', e3, actSrc, e4, actIn, e2]
  have hsy : Real.sqrt (Y y) * Real.sqrt (Y y) = Y y := Real.mul_self_sqrt (hY0 y)
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, dens]
  rw [← hm]
  calc Real.sqrt (Y y) * ((S.xi κc i x y).re * Real.sqrt (Y y) / m)
      = (S.xi κc i x y).re * (Real.sqrt (Y y) * Real.sqrt (Y y)) / m := by ring
    _ = (S.xi κc i x y).re * (Y y / m) := by rw [hsy]; ring

/-! ### The split of the main source -/

/-- The active part `Σ c_i Re(ξ_i μ_i)` of the main source. -/
def srcAct (κc : BandConsts) (x : ℝ) (f : BandSrc ι) : L2 :=
  ∑ k, S.Φc κc x f k • reL2 (S.actSrc κc (S.site k) x)

open Classical in
/-- The complementary well input `h_i`: the neutral part of an active input, a slow input. -/
def compIn (κc : BandConsts) (x : ℝ) (f : BandSrc ι) (i : ι) : L2 :=
  BandSrc.pW f i - if i ∈ S.active then S.actCoef κc x i f • S.actIn κc x i else 0

/-- The well `Y_i` off the fast unit disks. -/
def offPiece (i : ι) : Plane → ℝ := S.Ubᶜ.indicator (S.bs (S.Y i))

/-- The well `Y_i` on the fast unit disks. -/
def onPiece (i : ι) : Plane → ℝ := S.Ub.indicator (S.bs (S.Y i))

open Classical in
/-- The complementary sources off the fast unit disks. -/
def srcOff (κc : BandConsts) (x : ℝ) (f : BandSrc ι) : L2 :=
  ∑ i ∈ S.active ∪ S.slow, bddMulL2 (fun y => Real.sqrt (S.offPiece i y)) (S.compIn κc x f i)

open Classical in
/-- The complementary sources on the fast unit disks. -/
def srcOn (κc : BandConsts) (x : ℝ) (f : BandSrc ι) : L2 :=
  ∑ i ∈ S.active ∪ S.slow, bddMulL2 (fun y => Real.sqrt (S.onPiece i y)) (S.compIn κc x f i)

omit [Fintype ι] in
theorem isOpen_Ub : IsOpen S.Ub := isOpen_biUnion fun _ _ => isOpen_ball

open Classical in
theorem mainSrc_split (κc : BandConsts) (x : ℝ) (f : BandSrc ι) (hS : S.PiecesOK)
    (hfast : ∀ i ∈ S.active ∪ S.slow, i ∉ S.fast)
    (hact : ∀ i ∈ S.active, mulSqrt (S.bs (S.Y i)) (S.actIn κc x i) =
      reL2 (S.actSrc κc i x)) :
    S.mainSrc f = S.srcAct κc x f + mulSqrt S.resPiece (BandSrc.pR f) + S.srcOff κc x f +
      S.srcOn κc x f + mulSqrt S.midPiece (BandSrc.pM f) := by
  have hwell : ∀ i ∈ S.active ∪ S.slow, mulSqrt (S.bs (S.Y i)) (BandSrc.pW f i) =
      bddMulL2 (fun y => Real.sqrt (S.offPiece i y)) (S.compIn κc x f i) +
        bddMulL2 (fun y => Real.sqrt (S.onPiece i y)) (S.compIn κc x f i) +
        if i ∈ S.active then S.actCoef κc x i f • reL2 (S.actSrc κc i x) else 0 := by
    intro i hi
    have hw : S.wellPiece i = S.bs (S.Y i) := by simp [wellPiece, hfast i hi]
    have hm : Measurable (S.bs (S.Y i)) := hw ▸ hS.meas_well i
    have hb : ∃ B, ∀ y, S.bs (S.Y i) y ≤ B := hw ▸ hS.bdd_well i
    have hsplit := bddMulL2_sqrt_split hm hb S.isOpen_Ub.measurableSet (S.compIn κc x f i)
    have hpW : BandSrc.pW f i = S.compIn κc x f i +
        if i ∈ S.active then S.actCoef κc x i f • S.actIn κc x i else 0 := by
      simp only [compIn, sub_add_cancel]
    rw [hpW, map_add]
    by_cases ha : i ∈ S.active
    · simp only [ha, ↓reduceIte, map_smul, hact i ha]
      rw [show mulSqrt (S.bs (S.Y i)) (S.compIn κc x f i) =
        bddMulL2 (fun y => Real.sqrt (S.bs (S.Y i) y)) (S.compIn κc x f i) from rfl, hsplit]
      rfl
    · simp only [ha, ↓reduceIte, map_zero, add_zero]
      rw [show mulSqrt (S.bs (S.Y i)) (S.compIn κc x f i) =
        bddMulL2 (fun y => Real.sqrt (S.bs (S.Y i) y)) (S.compIn κc x f i) from rfl, hsplit]
      rfl
  have hsum : ∑ i ∈ S.active ∪ S.slow, mulSqrt (S.bs (S.Y i)) (BandSrc.pW f i) =
      S.srcOff κc x f + S.srcOn κc x f + S.srcAct κc x f := by
    rw [Finset.sum_congr rfl hwell, Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    rw [srcAct, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.2 Finset.subset_union_left, ← S.sum_site]
    rfl
  rw [mainSrc, hsum]
  abel

/-! ### The fast cores -/

omit [Fintype ι] in
theorem inner_coreDens (j : ι) (hCm : Measurable (S.bs (S.C j))) (hC0 : ∀ y, 0 ≤ S.bs (S.C j) y)
    (hCb : ∃ B, ∀ y, S.bs (S.C j) y ≤ B) (hCi : Integrable (S.bs (S.C j))) (w : H1) :
    ⟪S.coreDens j, toL2 w⟫_ℝ = coreMean (dens (S.bs (S.C j))) w := by
  rw [L2.inner_def, coreMean]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toL2Fun_of (memLp_two_dens hCm hC0 hCb hCi)] with y hy
  rw [coreDens, hy]
  simp only [inner, RCLike.re_to_real, star_trivial]

end BandSites

/-- `∫ C (w − A w)² = m Var_μ w` for `μ = C/m`, `A w = ∫ w μ`. -/
theorem integral_mul_sub_mean_sq {C : Plane → ℝ} (hCm : Measurable C) (hC0 : ∀ y, 0 ≤ C y)
    (hCb : ∃ B, ∀ y, C y ≤ B) (hCi : Integrable C) (hm : 0 < mass C) (w : L2) :
    ∫ y, C y * (w y - ∫ z, w z * dens C z) ^ 2 = mass C * coreVar (dens C) w := by
  obtain ⟨B, hB⟩ := hCb
  have hw2 : Integrable fun y => w y ^ 2 := by
    have := (L2.integrable_inner (𝕜 := ℝ) w w)
    refine this.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [inner, RCLike.re_to_real, star_trivial]; ring
  have hCL : MemLp C 2 volume := memLp_two_of_bdd hCm hC0 ⟨B, hB⟩ hCi
  have i1 : Integrable fun y => C y * w y ^ 2 := by
    refine hw2.bdd_mul (c := B) hCm.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hC0 y)]; exact hB y
  have i2 : Integrable fun y => C y * w y := by
    have := L2.integrable_inner (𝕜 := ℝ) (hCL.toLp C) w
    refine this.congr ?_
    filter_upwards [hCL.coeFn_toLp] with y hy
    simp only [inner, RCLike.re_to_real, star_trivial, hy]; ring
  have hAeq : (∫ z, w z * dens C z) = (∫ y, C y * w y) / mass C := by
    have e : (∫ z, w z * dens C z) = ∫ y, (mass C)⁻¹ * (C y * w y) :=
      integral_congr_ae (Filter.Eventually.of_forall fun y => by simp only [dens]; ring)
    rw [e, integral_const_mul]; ring
  have hVeq : coreVar (dens C) w =
      (∫ y, C y * w y ^ 2) / mass C - ((∫ y, C y * w y) / mass C) ^ 2 := by
    have e : (∫ z, w z ^ 2 * dens C z) = ∫ y, (mass C)⁻¹ * (C y * w y ^ 2) :=
      integral_congr_ae (Filter.Eventually.of_forall fun y => by simp only [dens]; ring)
    rw [coreVar, hAeq, e, integral_const_mul]; ring
  have hexp : ∀ A : ℝ, (∫ y, C y * (w y - A) ^ 2) =
      (∫ y, C y * w y ^ 2) - 2 * A * (∫ y, C y * w y) + A ^ 2 * mass C := by
    intro A
    have e : (fun y => C y * (w y - A) ^ 2) =
        fun y => (C y * w y ^ 2 - 2 * A * (C y * w y)) + A ^ 2 * C y := by
      funext y; ring
    have j1 : Integrable fun y => C y * w y ^ 2 - 2 * A * (C y * w y) :=
      i1.sub (i2.const_mul _)
    have j2 : Integrable fun y => 2 * A * (C y * w y) := i2.const_mul _
    have j3 : Integrable fun y => A ^ 2 * C y := hCi.const_mul _
    rw [e, integral_add j1 j3, integral_sub i1 j2, integral_const_mul, integral_const_mul]
    rfl
  rw [hexp, hVeq, hAeq]
  have hm0 : mass C ≠ 0 := hm.ne'
  field_simp
  ring

end LTSmallExp.Comparison
