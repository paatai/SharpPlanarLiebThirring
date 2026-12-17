import LTSmallExp.Comparison.Reduction.Squares.Sources
import LTSmallExp.Comparison.Reduction.Squares.FieldBounds
import LTSmallExp.Comparison.Reduction.Squares.Arith
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Completing the squares in band units

`SquaresData` collects the facts in band units used at a real `x` (lines 1536–1559): (variance),
(tails) and (very) in the forms of `Squares/Interface.lean`, the vanishing of the nonfast cores
and of the residual on the fast unit disks, the tails and masses of the active wells, the bounds
of the site vectors, the form bounds of the complementary wells and of `D_m`, the weight `q`,
and the gradient part of `‖𝒰c‖²`. From these, `SquaresData.fastRedForm_le` completes the squares:
in the Woodbury form of `Squares/Reduced.lean` put `V = U + u + V_off + V_on + V_M`, apply
(variance) to the homogeneous part `U + u + V_off` against `v + V_on + V_M`, (tails) to `w` and
(very) to `w − u`, and use `v − V'` as competitor for the response energy.
-/

open MeasureTheory Set Metric Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L2 H1 toL2 toL2Fun innerU grad testFunctions ofTest)
open AffineApprox Squares Classical

namespace BandSites

variable {ι : Type*} [Fintype ι] (S : BandSites ι)

/-- The factor `C_ξ · 16 e^{−2/(3g)}/(2πg)` between the active scalars and the coefficients of
the homogeneous source in (variance). -/
def srcFactor (κc : BandConsts) : ℝ :=
  κc.Cξ * 16 * Real.exp (-(2 / (3 * S.g))) / (2 * Real.pi * S.g)

omit [Fintype ι] in
theorem wellPiece_eq {i : ι} (hi : i ∉ S.fast) : S.wellPiece i = S.bs (S.Y i) := by
  simp [wellPiece, hi]

omit [Fintype ι] in
theorem coreWell_eq {j : ι} (hj : j ∈ S.fast) : S.wellPiece j = S.bs (S.C j) := by
  simp [wellPiece, hj]

omit [Fintype ι] in
theorem coreTail_eq {j : ι} (hj : j ∈ S.fast) : S.tailPiece j = S.bs (S.σ j) := by
  simp [tailPiece, hj]

omit [Fintype ι] in
theorem site_active (k : Fin S.nAct) : S.site k ∈ S.active := (S.enum k).2

/-- The facts in band units used to complete the squares at `x`. -/
structure SquaresData (κc : BandConsts) (x ε a b Bc Bt Bm : ℝ) : Prop where
  g_pos : 0 < S.g
  pieces : S.PiecesOK
  part : S.active ∪ S.slow = Finset.univ.filter fun i => i ∉ S.fast
  disj : Disjoint S.active S.slow
  core_int : ∀ j ∈ S.fast, Integrable (S.bs (S.C j))
  core_mass_pos : ∀ j ∈ S.fast, 0 < mass (S.bs (S.C j))
  core_mass_le : ∀ j ∈ S.fast, mass (S.bs (S.C j)) ≤ 6 * Real.pi * S.g
  variance : S.VarianceB (Real.exp x) ε a
  tails : S.TailsB a
  very : S.VeryB x b
  core_zero : ∀ i, i ∉ S.fast → ∀ y ∈ S.Ub, S.bs (S.C i) y = 0
  res_zero : ∀ y ∈ S.Ub, S.resPiece y = 0
  act_tail : ∀ i ∈ S.active, ∀ y ∈ S.Ub,
    S.bs (S.σ i) y ≤ 16 * Real.exp (-(1 / S.g)) * Real.exp (-(100 * dist y (S.xb i)))
  act_mass : ∀ i ∈ S.active, 2 * Real.pi * S.g ≤ mass (S.bs (S.Y i))
  act_int : ∀ i ∈ S.active, Integrable (S.bs (S.Y i))
  xi_meas : ∀ i ∈ S.active, Measurable (S.xi κc i x)
  xi_le : ∀ i ∈ S.active, ∀ y, ‖S.xi κc i x y‖ ≤ κc.Cξ
  form_off : ∀ φ : H1, ∑ i ∈ S.active ∪ S.slow, ∫ y, S.offPiece i y * toL2 φ y ^ 2 ≤
    Bc * innerU (Real.exp x) φ φ
  form_on : ∀ φ : H1, ∑ i ∈ S.active ∪ S.slow, ∫ y, S.onPiece i y * toL2 φ y ^ 2 ≤
    Bt * innerU (Real.exp x) φ φ
  form_mid : ∀ φ : H1, ∫ y, S.midPiece y * toL2 φ y ^ 2 ≤ Bm * innerU (Real.exp x) φ φ
  qb_le : ∀ y, S.qb y ≤ S.g * ∑ j ∈ S.fast, dens (S.bs (S.C j)) y
  qb_nonneg : ∀ y, 0 ≤ S.qb y
  ugram : ∀ (f : BandSrc ι) (U : H1), toL2 U = S.actU κc x f →
    (∫ y in S.Ωs, ‖(grad U : Plane → Plane) y‖ ^ 2) +
      (∑' l : ℕ, Real.exp (-(9000 * l)) * ∫ y in S.Ωl l, ‖(grad U : Plane → Plane) y‖ ^ 2) +
      ∑ i ∈ S.active, S.actCoef κc x i f ^ 2 * S.srcErr i ≤ S.uGram κc x f

variable {S} {κc : BandConsts} {x ε a b Bc Bt Bm : ℝ}

namespace SquaresData

variable (hD : S.SquaresData κc x ε a b Bc Bt Bm)
include hD

theorem notMem_fast {i : ι} (hi : i ∈ S.active ∪ S.slow) : i ∉ S.fast := by
  have := hD.part ▸ hi
  simpa using this

theorem notMem_fast_of_active {i : ι} (hi : i ∈ S.active) : i ∉ S.fast :=
  hD.notMem_fast (Finset.mem_union_left _ hi)

theorem Y_meas (i : ι) : Measurable (S.bs (S.Y i)) := by
  by_cases hi : i ∈ S.fast
  · have h1 := S.coreWell_eq hi ▸ hD.pieces.meas_well i
    have h2 := S.coreTail_eq hi ▸ hD.pieces.meas_tail i
    have : S.bs (S.Y i) = S.bs (S.C i) + S.bs (S.σ i) := funext fun y => S.bs_Y i y
    rw [this]; exact h1.add h2
  · exact S.wellPiece_eq hi ▸ hD.pieces.meas_well i

theorem Y_nonneg (i : ι) (y : Plane) : 0 ≤ S.bs (S.Y i) y := by
  by_cases hi : i ∈ S.fast
  · rw [S.bs_Y]
    exact add_nonneg (S.coreWell_eq hi ▸ hD.pieces.nonneg_well i y)
      (S.coreTail_eq hi ▸ hD.pieces.nonneg_tail i y)
  · exact S.wellPiece_eq hi ▸ hD.pieces.nonneg_well i y

theorem Y_bdd (i : ι) : ∃ B, ∀ y, S.bs (S.Y i) y ≤ B := by
  by_cases hi : i ∈ S.fast
  · obtain ⟨B₁, h1⟩ := S.coreWell_eq hi ▸ hD.pieces.bdd_well i
    obtain ⟨B₂, h2⟩ := S.coreTail_eq hi ▸ hD.pieces.bdd_tail i
    exact ⟨B₁ + B₂, fun y => by rw [S.bs_Y]; exact add_le_add (h1 y) (h2 y)⟩
  · exact S.wellPiece_eq hi ▸ hD.pieces.bdd_well i

theorem C_meas {j : ι} (hj : j ∈ S.fast) : Measurable (S.bs (S.C j)) :=
  S.coreWell_eq hj ▸ hD.pieces.meas_well j

theorem C_nonneg {j : ι} (hj : j ∈ S.fast) (y : Plane) : 0 ≤ S.bs (S.C j) y :=
  S.coreWell_eq hj ▸ hD.pieces.nonneg_well j y

theorem C_bdd {j : ι} (hj : j ∈ S.fast) : ∃ B, ∀ y, S.bs (S.C j) y ≤ B :=
  S.coreWell_eq hj ▸ hD.pieces.bdd_well j

theorem offPiece_meas (i : ι) : Measurable (S.offPiece i) :=
  (hD.Y_meas i).indicator S.isOpen_Ub.measurableSet.compl

theorem onPiece_meas (i : ι) : Measurable (S.onPiece i) :=
  (hD.Y_meas i).indicator S.isOpen_Ub.measurableSet

theorem offPiece_nonneg (i : ι) (y : Plane) : 0 ≤ S.offPiece i y :=
  indicator_nonneg (fun y _ => hD.Y_nonneg i y) y

theorem onPiece_nonneg (i : ι) (y : Plane) : 0 ≤ S.onPiece i y :=
  indicator_nonneg (fun y _ => hD.Y_nonneg i y) y

theorem offPiece_bdd (i : ι) : ∃ B, ∀ y, S.offPiece i y ≤ B := by
  obtain ⟨B, hB⟩ := hD.Y_bdd i
  exact ⟨max B 0, fun y => by
    unfold offPiece
    by_cases hy : y ∈ S.Ubᶜ
    · rw [indicator_of_mem hy]; exact (hB y).trans (le_max_left _ _)
    · rw [indicator_of_notMem hy]; exact le_max_right _ _⟩

theorem onPiece_bdd (i : ι) : ∃ B, ∀ y, S.onPiece i y ≤ B := by
  obtain ⟨B, hB⟩ := hD.Y_bdd i
  exact ⟨max B 0, fun y => by
    unfold onPiece
    by_cases hy : y ∈ S.Ub
    · rw [indicator_of_mem hy]; exact (hB y).trans (le_max_left _ _)
    · rw [indicator_of_notMem hy]; exact le_max_right _ _⟩

theorem memLp_xi_dens (i : ι) (hi : i ∈ S.active) :
    MemLp (fun y => S.xi κc i x y * ((dens (S.bs (S.Y i)) y : ℝ) : ℂ)) 2 volume := by
  have hC0 : 0 ≤ κc.Cξ := (norm_nonneg _).trans (hD.xi_le i hi 0)
  have hd := memLp_two_dens (hD.Y_meas i) (hD.Y_nonneg i) (hD.Y_bdd i) (hD.act_int i hi)
  have hdm : Measurable (dens (S.bs (S.Y i))) := (hD.Y_meas i).div_const _
  refine (hd.const_mul κc.Cξ).of_le
    ((hD.xi_meas i hi).mul (Complex.measurable_ofReal.comp hdm)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg hC0]
  exact mul_le_mul_of_nonneg_right (hD.xi_le i hi y) (abs_nonneg _)

theorem coeFn_reL2_actSrc (i : ι) (hi : i ∈ S.active) :
    (reL2 (S.actSrc κc i x) : Plane → ℝ) =ᵐ[volume]
      fun y => (S.xi κc i x y).re * dens (S.bs (S.Y i)) y := by
  filter_upwards [ElimReal.coeFn_reL2 (S.actSrc κc i x),
    coeFn_toL2CFun_of (hD.memLp_xi_dens i hi)] with y e1 e2
  rw [e1, actSrc, e2]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

theorem mulSqrt_actIn' (i : ι) (hi : i ∈ S.active) :
    mulSqrt (S.bs (S.Y i)) (S.actIn κc x i) = reL2 (S.actSrc κc i x) :=
  S.mulSqrt_actIn κc x i (hD.Y_meas i) (hD.Y_nonneg i) (hD.Y_bdd i) (hD.act_int i hi)
    (hD.xi_meas i hi) (hD.xi_le i hi)

end SquaresData

/-- The homogeneous source of (variance) on the fast unit disks. -/
def homSrc (κc : BandConsts) (x : ℝ) (f : BandSrc ι) : Plane → ℝ :=
  S.Ub.indicator fun y => ∑ k, S.Φc κc x f k *
    ((S.xi κc (S.site k) x y).re * dens (S.bs (S.Y (S.site k))) y)

namespace SquaresData

variable (hD : S.SquaresData κc x ε a b Bc Bt Bm)
include hD

theorem homSrc_meas (f : BandSrc ι) : Measurable (S.homSrc κc x f) := by
  refine Measurable.indicator ?_ S.isOpen_Ub.measurableSet
  refine Finset.measurable_sum _ fun k _ => ?_
  exact measurable_const.mul ((Complex.measurable_re.comp (hD.xi_meas _ (S.site_active k))).mul
    ((hD.Y_meas _).div_const _))

/-- The pairing of the homogeneous part of the main source with a test function supported in
the fast unit disks. -/
theorem inner_hom_test (f : BandSrc ι) (φ : LTFixedRank.testFunctions)
    (hφ : tsupport (φ : Plane → ℝ) ⊆ S.Ub) :
    ⟪S.srcAct κc x f + mulSqrt S.resPiece (BandSrc.pR f) + S.srcOff κc x f,
      toL2 (ofTest φ)⟫_ℝ = ∫ y, S.homSrc κc x f y * (φ : Plane → ℝ) y := by
  classical
  have hφ0 : ∀ y, y ∉ S.Ub → (φ : Plane → ℝ) y = 0 := fun y hy => by
    by_contra h; exact hy (hφ (subset_tsupport _ h))
  have hφae : (toL2 (ofTest φ) : Plane → ℝ) =ᵐ[volume] (φ : Plane → ℝ) := by
    rw [LTFixedRank.toL2_ofTest]; exact MemLp.coeFn_toLp _
  have hact : (S.srcAct κc x f : Plane → ℝ) =ᵐ[volume] fun y => ∑ k, S.Φc κc x f k *
      ((S.xi κc (S.site k) x y).re * dens (S.bs (S.Y (S.site k))) y) := by
    have h1 := coeFn_finset_sum Finset.univ
      (fun k => S.Φc κc x f k • reL2 (S.actSrc κc (S.site k) x))
    have h2 : ∀ᵐ y ∂volume, ∀ k : Fin S.nAct,
        ((S.Φc κc x f k • reL2 (S.actSrc κc (S.site k) x) : L2) : Plane → ℝ) y =
          S.Φc κc x f k * ((S.xi κc (S.site k) x y).re * dens (S.bs (S.Y (S.site k))) y) := by
      rw [ae_all_iff]
      intro k
      filter_upwards [Lp.coeFn_smul (S.Φc κc x f k) (reL2 (S.actSrc κc (S.site k) x)),
        hD.coeFn_reL2_actSrc (S.site k) (S.site_active k)] with y e1 e2
      rw [e1, Pi.smul_apply, e2, smul_eq_mul]
    filter_upwards [h1, h2] with y e1 e2
    rw [srcAct, e1]
    exact Finset.sum_congr rfl fun k _ => e2 k
  have hres : (mulSqrt S.resPiece (BandSrc.pR f) : Plane → ℝ) =ᵐ[volume]
      fun y => Real.sqrt (S.resPiece y) * (BandSrc.pR f : Plane → ℝ) y :=
    coeFn_mulSqrt hD.pieces.meas_res (hD.pieces.bdd_res) _
  have hoff : (S.srcOff κc x f : Plane → ℝ) =ᵐ[volume] fun y =>
      ∑ i ∈ S.active ∪ S.slow, Real.sqrt (S.offPiece i y) * (S.compIn κc x f i : Plane → ℝ) y := by
    have h1 := coeFn_finset_sum (S.active ∪ S.slow)
      (fun i => bddMulL2 (fun y => Real.sqrt (S.offPiece i y)) (S.compIn κc x f i))
    have h2 : ∀ᵐ y ∂volume, ∀ i ∈ S.active ∪ S.slow,
        (bddMulL2 (fun y => Real.sqrt (S.offPiece i y)) (S.compIn κc x f i) : Plane → ℝ) y =
          Real.sqrt (S.offPiece i y) * (S.compIn κc x f i : Plane → ℝ) y := by
      rw [Filter.eventually_all_finset]
      intro i _
      exact coeFn_mulSqrt (hD.offPiece_meas i) (hD.offPiece_bdd i) _
    filter_upwards [h1, h2] with y e1 e2
    rw [srcOff, e1]
    exact Finset.sum_congr rfl fun i hi => e2 i hi
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add (S.srcAct κc x f + mulSqrt S.resPiece (BandSrc.pR f))
      (S.srcOff κc x f), Lp.coeFn_add (S.srcAct κc x f) (mulSqrt S.resPiece (BandSrc.pR f)),
    hact, hres, hoff, hφae] with y e1 e2 e3 e4 e5 e6
  simp only [inner, RCLike.re_to_real, star_trivial]
  rw [e1, Pi.add_apply, e2, Pi.add_apply, e3, e4, e5, e6]
  by_cases hy : y ∈ S.Ub
  · have hoff0 : ∀ i ∈ S.active ∪ S.slow,
        Real.sqrt (S.offPiece i y) * (S.compIn κc x f i : Plane → ℝ) y = 0 := fun i _ => by
      simp [offPiece, hy]
    rw [homSrc, indicator_of_mem hy, hD.res_zero y hy, Finset.sum_congr rfl hoff0]
    simp only [Real.sqrt_zero, zero_mul, add_zero, Finset.sum_const_zero]
    ring
  · rw [hφ0 y hy]
    simp

/-- The bound of the homogeneous source on the fast unit disks. -/
theorem homSrc_bound (f : BandSrc ι) : ∀ y ∈ S.Ub, |S.homSrc κc x f y| ≤
    Real.exp (-(1 / (3 * S.g))) * ∑ i ∈ S.active,
      |S.srcFactor κc * S.actCoef κc x i f| * Real.exp (-(100 * dist y (S.xb i))) := by
  intro y hy
  have hg := hD.g_pos
  have hg0 : S.g ≠ 0 := hg.ne'
  have hterm : ∀ i ∈ S.active,
      |S.actCoef κc x i f * ((S.xi κc i x y).re * dens (S.bs (S.Y i)) y)| ≤
        Real.exp (-(1 / (3 * S.g))) *
          (|S.srcFactor κc * S.actCoef κc x i f| * Real.exp (-(100 * dist y (S.xb i)))) := by
    intro i hi
    have hC0 : 0 ≤ κc.Cξ := (norm_nonneg _).trans (hD.xi_le i hi 0)
    have hY : S.bs (S.Y i) y = S.bs (S.σ i) y := by
      rw [S.bs_Y, hD.core_zero i (hD.notMem_fast_of_active hi) y hy, zero_add]
    have hm := hD.act_mass i hi
    have h2pg : 0 < 2 * Real.pi * S.g := by positivity
    have hσ0 : 0 ≤ S.bs (S.σ i) y := hY ▸ hD.Y_nonneg i y
    have hd : dens (S.bs (S.Y i)) y ≤ 16 * Real.exp (-(1 / S.g)) *
        Real.exp (-(100 * dist y (S.xb i))) / (2 * Real.pi * S.g) := by
      rw [dens, hY]
      calc S.bs (S.σ i) y / mass (S.bs (S.Y i)) ≤ S.bs (S.σ i) y / (2 * Real.pi * S.g) :=
            div_le_div_of_nonneg_left hσ0 h2pg hm
        _ ≤ _ := div_le_div_of_nonneg_right (hD.act_tail i hi y hy) h2pg.le
    have hd0 : 0 ≤ dens (S.bs (S.Y i)) y := dens_nonneg (hD.Y_nonneg i) y
    have hre : |(S.xi κc i x y).re| ≤ κc.Cξ :=
      (Complex.abs_re_le_norm _).trans (hD.xi_le i hi y)
    have hsf : 0 ≤ S.srcFactor κc := by unfold srcFactor; positivity
    have hexp : Real.exp (-(1 / S.g)) =
        Real.exp (-(1 / (3 * S.g))) * Real.exp (-(2 / (3 * S.g))) := by
      rw [← Real.exp_add]; congr 1; field_simp; ring
    rw [abs_mul, abs_mul, abs_of_nonneg hd0, abs_mul, abs_of_nonneg hsf]
    calc |S.actCoef κc x i f| * (|(S.xi κc i x y).re| * dens (S.bs (S.Y i)) y)
        ≤ |S.actCoef κc x i f| * (κc.Cξ * (16 * Real.exp (-(1 / S.g)) *
            Real.exp (-(100 * dist y (S.xb i))) / (2 * Real.pi * S.g))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hre hd hd0 hC0) (abs_nonneg _)
      _ = _ := by rw [srcFactor, hexp]; ring
  calc |S.homSrc κc x f y| = |∑ k, S.Φc κc x f k *
        ((S.xi κc (S.site k) x y).re * dens (S.bs (S.Y (S.site k))) y)| := by
        rw [homSrc, indicator_of_mem hy]
    _ ≤ ∑ k, |S.Φc κc x f k *
        ((S.xi κc (S.site k) x y).re * dens (S.bs (S.Y (S.site k))) y)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ S.active, |S.actCoef κc x i f * ((S.xi κc i x y).re * dens (S.bs (S.Y i)) y)| :=
        S.sum_site (fun i => |S.actCoef κc x i f * ((S.xi κc i x y).re * dens (S.bs (S.Y i)) y)|)
    _ ≤ ∑ i ∈ S.active, Real.exp (-(1 / (3 * S.g))) *
          (|S.srcFactor κc * S.actCoef κc x i f| * Real.exp (-(100 * dist y (S.xb i)))) :=
        Finset.sum_le_sum hterm
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- `∫ C_j (w − A_j w)² = m_j Var_j w` for a fast site `j`. -/
theorem var_cost (w : H1) {j : ι} (hj : j ∈ S.fast) :
    ∫ y, S.bs (S.C j) y * (toL2 w y - ⟪S.coreDens j, toL2 w⟫_ℝ) ^ 2 =
      mass (S.bs (S.C j)) * coreVar (dens (S.bs (S.C j))) (toL2 w) := by
  rw [S.inner_coreDens j (hD.C_meas hj) (hD.C_nonneg hj) (hD.C_bdd hj) (hD.core_int j hj),
    coreMean]
  exact integral_mul_sub_mean_sq (hD.C_meas hj) (hD.C_nonneg hj) (hD.C_bdd hj)
    (hD.core_int j hj) (hD.core_mass_pos j hj) (toL2 w)

theorem coreVar_nonneg (w : H1) {j : ι} (hj : j ∈ S.fast) :
    0 ≤ coreVar (dens (S.bs (S.C j))) (toL2 w) := by
  have h0 : 0 ≤ ∫ y, S.bs (S.C j) y * (toL2 w y - ⟪S.coreDens j, toL2 w⟫_ℝ) ^ 2 :=
    integral_nonneg fun y => mul_nonneg (hD.C_nonneg hj y) (sq_nonneg _)
  rw [hD.var_cost w hj] at h0
  exact (mul_nonneg_iff_of_pos_left (hD.core_mass_pos j hj)).1 h0

/-- The variance cost `Σ m_j Var_j w ≤ 19 g Σ Var_j w` (`m_j ≤ 6πg`). -/
theorem var_cost_le (w : H1) :
    (∑ j ∈ S.fast, ∫ y, S.bs (S.C j) y * (toL2 w y - ⟪S.coreDens j, toL2 w⟫_ℝ) ^ 2) ≤
      19 * (S.g * ∑ j ∈ S.fast, coreVar (dens (S.bs (S.C j))) (toL2 w)) := by
  have hpi : 6 * Real.pi ≤ 19 := by have := Real.pi_lt_d2; norm_num at this; linarith
  have hg := hD.g_pos
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [hD.var_cost w hj]
  have hv := hD.coreVar_nonneg w hj
  have hm : mass (S.bs (S.C j)) ≤ 19 * S.g := by
    have := hD.core_mass_le j hj
    nlinarith
  calc mass (S.bs (S.C j)) * coreVar (dens (S.bs (S.C j))) (toL2 w)
      ≤ (19 * S.g) * coreVar (dens (S.bs (S.C j))) (toL2 w) := mul_le_mul_of_nonneg_right hm hv
    _ = 19 * (S.g * coreVar (dens (S.bs (S.C j))) (toL2 w)) := by ring

/-- `∫ q w² ≤ g Σ_fast ((A_j w)² + Var_j w)`. -/
theorem integral_qb_le (w : H1) :
    ∫ y, S.qb y * toL2 w y ^ 2 ≤
      S.g * (∑ j ∈ S.fast, coreMean (dens (S.bs (S.C j))) w ^ 2) +
        S.g * ∑ j ∈ S.fast, coreVar (dens (S.bs (S.C j))) (toL2 w) := by
  have hw2 : Integrable fun y => toL2 w y ^ 2 :=
    (L2.integrable_inner (𝕜 := ℝ) (toL2 w) (toL2 w)).congr
      (Filter.Eventually.of_forall fun y => by simp only [inner, RCLike.re_to_real, star_trivial]; ring)
  have hdi : ∀ j ∈ S.fast, Integrable fun y => toL2 w y ^ 2 * dens (S.bs (S.C j)) y := by
    intro j hj
    obtain ⟨B, hB⟩ := bdd_dens (hD.C_nonneg hj) (hD.C_bdd hj)
    have hdm : Measurable (dens (S.bs (S.C j))) := (hD.C_meas hj).div_const _
    have := hw2.bdd_mul (c := B) hdm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (dens_nonneg (hD.C_nonneg hj) y)]; exact hB y)
    exact this.congr (Filter.Eventually.of_forall fun y => mul_comm _ _)
  have hsum : Integrable fun y => S.g * ∑ j ∈ S.fast, toL2 w y ^ 2 * dens (S.bs (S.C j)) y :=
    (integrable_finsetSum _ hdi).const_mul _
  calc ∫ y, S.qb y * toL2 w y ^ 2
      ≤ ∫ y, S.g * ∑ j ∈ S.fast, toL2 w y ^ 2 * dens (S.bs (S.C j)) y := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y =>
          mul_nonneg (hD.qb_nonneg y) (sq_nonneg _)) hsum (Filter.Eventually.of_forall fun y => ?_)
        have := mul_le_mul_of_nonneg_right (hD.qb_le y) (sq_nonneg (toL2 w y))
        refine this.trans_eq ?_
        rw [mul_assoc, Finset.sum_mul]
        congr 1
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    _ = S.g * ∑ j ∈ S.fast, ∫ y, toL2 w y ^ 2 * dens (S.bs (S.C j)) y := by
        rw [integral_const_mul, integral_finsetSum _ hdi]
    _ = _ := by
        rw [← mul_add, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [coreVar, coreMean]
        ring

end SquaresData

omit [Fintype ι] in
/-- The field of the active part of the source is `U = Σ c_i Re u_i(x)`. -/
theorem toL2_eq_actU (κc : BandConsts) (x : ℝ) (f : BandSrc ι) {U : H1}
    (hU : toL2 U = LTFixedRank.resolvent 0 (Real.exp x) (S.srcAct κc x f)) :
    toL2 U = S.actU κc x f := by
  rw [hU, srcAct, map_sum, actU]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, actField, ElimReal.reL2_freeResC_exp]

omit [Fintype ι] in
/-- The complementary inputs and the `D_m` input make up `‖f‖²` of the complementary
variables. -/
theorem sum_compIn_add (κc : BandConsts) (x : ℝ) (f : BandSrc ι)
    (hdisj : Disjoint S.active S.slow) :
    ∑ i ∈ S.active ∪ S.slow, ‖S.compIn κc x f i‖ ^ 2 + ‖BandSrc.pM f‖ ^ 2 =
      S.compNorm κc x f := by
  rw [Finset.sum_union hdisj, compNorm]
  congr 2
  · exact Finset.sum_congr rfl fun i hi => by simp [compIn, hi]
  · exact Finset.sum_congr rfl fun j hj => by
      have : j ∉ S.active := fun h => Finset.disjoint_left.1 hdisj h hj
      simp [compIn, this]

end BandSites

end LTSmallExp.Comparison
