import LTSmallExp.Comparison.Reduction.BandDataOps
import LTSmallExp.Comparison.Reduction.BandDataHypDefs

/-!
# Section 9: the analytic fields of the band data

The matrices `Q`, `J₀` and the sources `s_i^λ` of the band data are holomorphic on the band
rectangle, symmetric, and real on the real axis (lines 1450–1452, 1559–1565 and 1585).

Every entry of `Q` and `J₀` is a pairing `⟪f(z̄), T(z) h(z)⟫` of active sources, fields or their
gradients against the resolvents `G(e^{2z})`, `G_{k,q}(e^{2z})` or a real multiplication
operator. On the band rectangle the active sources satisfy `f_i(z̄) = conj f_i(z)`, so the entry
is the complex bilinear pairing `bilinC f(z) (T(z) h(z)) = ∫ f(z) · T(z) h(z)` of holomorphic
families, which is holomorphic. Symmetry is the complex symmetry of `G`, `G_{k,q}` and of the
multiplication operators, and the conjugation property only uses their adjoints.

The facts about the active sources used here are collected in `BandSites.AnalyticHyp`.
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ComplexConjugate Matrix

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L2C)

/-! ### Pairings, multiplication operators and site means -/

theorem norm_bilinC_le (a b : L2C) : ‖bilinC a b‖ ≤ ‖a‖ * ‖b‖ := by
  rw [bilinC_def, ← norm_conjL2 a]
  exact norm_inner_le_norm _ _

/-- Multiplication operators are complex symmetric. -/
theorem transpose_mulL2C (m : Plane → ℂ) :
    ElimCol.conjOp (ContinuousLinearMap.adjoint (mulL2C m)) = mulL2C m := by
  rw [adjoint_mulL2C, ElimCol.conjOp_mulL2C]
  simp only [Complex.conj_conj]

theorem transpose_indMulC (A : Set Plane) :
    ElimCol.conjOp (ContinuousLinearMap.adjoint (indMulC A)) = indMulC A :=
  transpose_mulL2C _

theorem adjoint_indMulC (A : Set Plane) :
    ContinuousLinearMap.adjoint (indMulC A) = indMulC A := by
  rw [indMulC, adjoint_mulL2C]
  congr 1
  funext ξ
  by_cases h : ξ ∈ A <;> simp [h]

theorem inner_indMulC_left (A : Set Plane) (a b : L2C) :
    ⟪indMulC A a, b⟫_ℂ = ⟪a, indMulC A b⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_indMulC]

theorem norm_indMulC_le (A : Set Plane) : ‖indMulC A‖ ≤ 1 := by
  have hb : ∀ ξ, ‖A.indicator (fun _ => (1 : ℂ)) ξ‖ ≤ 1 := fun ξ => by
    by_cases h : ξ ∈ A <;> simp [h]
  by_cases hm : Measurable (A.indicator fun _ => (1 : ℂ))
  · exact norm_mulL2C_le hm hb
  · rw [indMulC, mulL2C, dite_eq_right (fun h => hm h.1), norm_zero]
    exact zero_le_one

/-- `G(s) − G_{k,q}(s)` is complex symmetric. -/
theorem transpose_freeResC_sub_fastResC (q : Plane → ℝ) (s : ℂ) :
    ElimCol.conjOp (ContinuousLinearMap.adjoint (freeResC s - fastResC q s)) =
      freeResC s - fastResC q s := by
  rw [map_sub, ElimCol.conjOp_sub, ElimCol.transpose_freeResC, adjoint_fastResC,
    conjOp_fastResC, Complex.conj_conj]

theorem adjoint_freeResC_sub_fastResC (q : Plane → ℝ) (s : ℂ) :
    ContinuousLinearMap.adjoint (freeResC s - fastResC q s) =
      freeResC (starRingEnd ℂ s) - fastResC q (starRingEnd ℂ s) := by
  rw [map_sub, adjoint_freeResC, adjoint_fastResC]

/-- The `μ_W`-mean of a conjugate field is the conjugate mean. -/
theorem siteMeanC_conjL2 (W : Plane → ℝ) (u : L2C) :
    siteMeanC W (conjL2 u) = starRingEnd ℂ (siteMeanC W u) := by
  rw [siteMeanC, siteMeanC, ← integral_conj]
  have hac : siteMeasure W ≪ volume := withDensity_absolutelyContinuous _ _
  exact integral_congr_ae (hac.ae_le (coeFn_conjL2 u))

theorem memLp_densC {W : Plane → ℝ} (h2 : MemLp (dens W) 2 volume) :
    MemLp (fun y => (dens W y : ℂ)) 2 volume :=
  MemLp.ofReal h2

/-- The density `μ_W` as an element of `L²(ℝ²; ℂ)`. -/
def densL2C {W : Plane → ℝ} (h2 : MemLp (dens W) 2 volume) : L2C :=
  (memLp_densC h2).toLp _

/-- For a square-integrable density the `μ_W`-mean is the pairing with the density. -/
theorem siteMeanC_eq_inner {W : Plane → ℝ} (hm : Measurable (dens W)) (h0 : ∀ y, 0 ≤ dens W y)
    (h2 : MemLp (dens W) 2 volume) (u : L2C) :
    siteMeanC W u = ⟪densL2C h2, u⟫_ℂ := by
  rw [siteMeanC, siteMeasure, integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_densC h2).coeFn_toLp] with y hy
  rw [densL2C, hy, ENNReal.toReal_ofReal (h0 y), Complex.real_smul, RCLike.inner_apply,
    Complex.conj_ofReal, mul_comm]

/-- `√μ_W` is real. -/
theorem conjL2_sqrtDensC (W : Plane → ℝ) : conjL2 (sqrtDensC W) = sqrtDensC W := by
  unfold sqrtDensC toL2CFun
  split_ifs with h
  · refine Lp.ext ?_
    filter_upwards [coeFn_conjL2 (h.toLp _), h.coeFn_toLp] with y h1 h2
    rw [h1, h2, Complex.conj_ofReal]
  · exact map_zero conjL2

theorem summable_exp_neg_nine_thousand_mul :
    Summable fun j : ℕ => Real.exp (-(9000 * j)) := by
  refine (summable_geometric_of_lt_one (Real.exp_nonneg (-9000))
    (Real.exp_lt_one_iff.2 (by norm_num))).congr fun j => ?_
  rw [← Real.exp_nat_mul]
  congr 1
  ring

/-- Entrywise holomorphy of a matrix-valued function. -/
theorem differentiableOn_matrix {n : Type*} [Fintype n] {F : ℂ → Matrix n n ℂ} {U : Set ℂ}
    (h : ∀ k l, DifferentiableOn ℂ (fun z => F z k l) U) : DifferentiableOn ℂ F U := by
  have : DifferentiableOn ℂ (fun z => fun k l => F z k l) U :=
    differentiableOn_pi.2 fun k => differentiableOn_pi.2 fun l => h k l
  exact this

/-! ### The operator families on the band rectangle -/

section Families

variable {d : ℝ}

theorem re_exp_two_mul_pos (hd : d ≤ 1) {z : ℂ} (hz : z ∈ bandRect d) :
    0 < (Complex.exp (2 * z)).re :=
  lt_of_lt_of_le (by norm_num) (re_exp_two_mul_ge hd hz)

theorem differentiableOn_freeResC_band (hd : d ≤ 1) :
    DifferentiableOn ℂ (fun z => freeResC (Complex.exp (2 * z))) (bandRect d) := fun z hz => by
  have h1 : DifferentiableAt ℂ freeResC (Complex.exp (2 * z)) :=
    differentiableAt_freeResC (re_exp_two_mul_pos hd hz)
  exact (h1.comp z (differentiableAt_exp_two_mul z)).differentiableWithinAt

theorem differentiableOn_freeGradC_band (hd : d ≤ 1) (m : Fin 2) :
    DifferentiableOn ℂ (fun z => freeGradC m (Complex.exp (2 * z))) (bandRect d) := fun z hz => by
  have h1 : DifferentiableAt ℂ (freeGradC m) (Complex.exp (2 * z)) :=
    differentiableAt_freeGradC m (re_exp_two_mul_pos hd hz)
  exact (h1.comp z (differentiableAt_exp_two_mul z)).differentiableWithinAt

theorem differentiableOn_fastResC_band (hd : d ≤ 1) (q : Plane → ℝ) :
    DifferentiableOn ℂ (fun z => fastResC q (Complex.exp (2 * z))) (bandRect d) := fun z hz => by
  have h1 : DifferentiableAt ℂ (fastResC q) (Complex.exp (2 * z)) :=
    differentiableAt_fastResC q (re_exp_two_mul_pos hd hz)
  exact (h1.comp z (differentiableAt_exp_two_mul z)).differentiableWithinAt

theorem norm_freeGradC_band_le (hd : d ≤ 1) (m : Fin 2) {z : ℂ} (hz : z ∈ bandRect d) :
    ‖freeGradC m (Complex.exp (2 * z))‖ ≤ 4 := by
  have hre := re_exp_two_mul_ge hd hz
  refine (norm_freeGradC_le m (re_exp_two_mul_pos hd hz)).trans ?_
  have hsq : 1 / 8 ≤ Real.sqrt (Complex.exp (2 * z)).re :=
    (Real.le_sqrt' (by norm_num)).2 (by nlinarith)
  calc 1 / (2 * Real.sqrt (Complex.exp (2 * z)).re) ≤ 1 / (2 * (1 / 8)) :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
    _ = 4 := by norm_num

end Families

/-! ### The band data -/

namespace BandSites

variable {ι : Type*}

/-- The facts about the active sources of a band behind the analytic fields: holomorphy on the
band rectangle, `f_i(z̄) = conj f_i(z)` there, a uniform bound, and measurable, nonnegative,
square-integrable site densities `μ̂_i`. -/
structure AnalyticHyp (S : BandSites ι) (κc : BandConsts) : Prop where
  d_le : Scales.d₀' S.g ≤ 1
  src_holo : ∀ i ∈ S.active, DifferentiableOn ℂ (S.actSrc κc i) (bandRect (Scales.d₀' S.g))
  src_conj : ∀ i ∈ S.active, ∀ z ∈ bandRect (Scales.d₀' S.g),
    S.actSrc κc i (starRingEnd ℂ z) = conjL2 (S.actSrc κc i z)
  src_bound : ∃ B, ∀ i ∈ S.active, ∀ z ∈ bandRect (Scales.d₀' S.g), ‖S.actSrc κc i z‖ ≤ B
  dens_meas : ∀ i ∈ S.active, Measurable (dens (S.bs (S.Y i)))
  dens_nonneg : ∀ i ∈ S.active, ∀ y, 0 ≤ dens (S.bs (S.Y i)) y
  dens_memLp : ∀ i ∈ S.active, MemLp (dens (S.bs (S.Y i))) 2 volume

variable {S : BandSites ι} {κc : BandConsts}

theorem site_mem (k : Fin S.nAct) : S.site k ∈ S.active := (S.enum k).2

namespace AnalyticHyp

variable (h : S.AnalyticHyp κc)
include h

/-! #### Fields and gradients of the active sites -/

theorem actField_holo {i : ι} (hi : i ∈ S.active) :
    DifferentiableOn ℂ (S.actField κc i) (bandRect (Scales.d₀' S.g)) :=
  (differentiableOn_freeResC_band h.d_le).clm_apply (h.src_holo i hi)

theorem actField_conj {i : ι} (hi : i ∈ S.active) {z : ℂ}
    (hz : z ∈ bandRect (Scales.d₀' S.g)) :
    S.actField κc i (starRingEnd ℂ z) = conjL2 (S.actField κc i z) := by
  rw [actField, actField, h.src_conj i hi z hz, exp_two_mul_conj, conjL2_freeResC]

theorem gradCol_holo (m : Fin 2) {i : ι} (hi : i ∈ S.active) :
    DifferentiableOn ℂ (S.gradCol κc m i) (bandRect (Scales.d₀' S.g)) :=
  (differentiableOn_freeGradC_band h.d_le m).clm_apply (h.src_holo i hi)

theorem gradCol_conj (m : Fin 2) {i : ι} (hi : i ∈ S.active) {z : ℂ}
    (hz : z ∈ bandRect (Scales.d₀' S.g)) :
    S.gradCol κc m i (starRingEnd ℂ z) = conjL2 (S.gradCol κc m i z) := by
  rw [gradCol, gradCol, h.src_conj i hi z hz, exp_two_mul_conj, conjL2_freeGradC]

theorem norm_gradCol_le : ∃ B, ∀ m : Fin 2, ∀ i ∈ S.active, ∀ z ∈ bandRect (Scales.d₀' S.g),
    ‖S.gradCol κc m i z‖ ≤ B := by
  obtain ⟨B, hB⟩ := h.src_bound
  refine ⟨4 * B, fun m i hi z hz => ?_⟩
  calc ‖S.gradCol κc m i z‖
      ≤ ‖freeGradC m (Complex.exp (2 * z))‖ * ‖S.actSrc κc i z‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ 4 * B :=
        mul_le_mul (norm_freeGradC_band_le h.d_le m hz) (hB i hi z hz) (norm_nonneg _)
          (by norm_num)

theorem nCol_holo {j i : ι} (hj : j ∈ S.active) (hi : i ∈ S.active) :
    DifferentiableOn ℂ (S.nCol κc j i) (bandRect (Scales.d₀' S.g)) := by
  by_cases hji : j = i
  · have e : S.nCol κc j i = fun _ => 0 := by funext z; rw [nCol, ite_eq_left hji]
    rw [e]
    exact differentiableOn_const _
  · have e : S.nCol κc j i = fun z => ((2 * Real.pi : ℝ) : ℂ) •
        (sqrtMulC (dens (S.bs (S.Y j))) (S.actField κc i z) -
          innerSL ℂ (densL2C (h.dens_memLp j hj)) (S.actField κc i z) •
            sqrtDensC (S.bs (S.Y j))) := by
      funext z
      rw [nCol, ite_eq_right hji, innerSL_apply_apply,
        siteMeanC_eq_inner (h.dens_meas j hj) (h.dens_nonneg j hj) (h.dens_memLp j hj)]
    rw [e]
    refine DifferentiableOn.fun_const_smul (DifferentiableOn.fun_sub ?_ ?_) _
    · exact (differentiableOn_const _).clm_apply (h.actField_holo hi)
    · exact ((differentiableOn_const _).clm_apply (h.actField_holo hi)).smul_const _

theorem nCol_conj {j i : ι} (hi : i ∈ S.active) {z : ℂ} (hz : z ∈ bandRect (Scales.d₀' S.g)) :
    S.nCol κc j i (starRingEnd ℂ z) = conjL2 (S.nCol κc j i z) := by
  unfold nCol
  split_ifs with hji
  · exact (map_zero conjL2).symm
  · rw [h.actField_conj hi hz, siteMeanC_conjL2, conjL2_smul, map_sub, conjL2_smul,
      conjL2_sqrtMulC, conjL2_sqrtDensC, Complex.conj_ofReal]

theorem pCol_holo (j : ι) {i : ι} (hi : i ∈ S.active) :
    DifferentiableOn ℂ (S.pCol κc j i) (bandRect (Scales.d₀' S.g)) :=
  ((differentiableOn_const _).clm_apply (h.actField_holo hi)).fun_const_smul _

theorem pCol_conj (j : ι) {i : ι} (hi : i ∈ S.active) {z : ℂ}
    (hz : z ∈ bandRect (Scales.d₀' S.g)) :
    S.pCol κc j i (starRingEnd ℂ z) = conjL2 (S.pCol κc j i z) := by
  rw [pCol, pCol, h.actField_conj hi hz, conjL2_smul, conjL2_sqrtMulC, Complex.conj_ofReal]

/-! #### The entries on the band rectangle -/

theorem Qm_apply {z : ℂ} (hz : z ∈ bandRect (Scales.d₀' S.g)) (k l : Fin S.nAct) :
    S.Qm κc z k l = if k = l then 0 else ((2 * Real.pi : ℝ) : ℂ) *
      bilinC (S.actSrc κc (S.site k) z)
        (freeResC (Complex.exp (2 * z)) (S.actSrc κc (S.site l) z)) := by
  rw [Qm, Matrix.of_apply, h.src_conj _ (site_mem k) z hz, bilinC_def]

theorem Fm_apply (lam : ℝ) {z : ℂ} (hz : z ∈ bandRect (Scales.d₀' S.g)) (k l : Fin S.nAct) :
    S.Fm lam κc z k l = (lam : ℂ) * bilinC (S.actSrc κc (S.site k) z)
      ((freeResC (Complex.exp (2 * z)) - fastResC S.qb (Complex.exp (2 * z)))
        (S.actSrc κc (S.site l) z)) := by
  rw [Fm, Matrix.of_apply, h.src_conj _ (site_mem k) z hz, bilinC_def]

theorem UtU_apply [Fintype ι] {z : ℂ} (hz : z ∈ bandRect (Scales.d₀' S.g)) (k l : Fin S.nAct) :
    S.UtU κc z k l = (∑ m : Fin 2,
      (bilinC (S.gradCol κc m (S.site k) z) (indMulC S.Ωs (S.gradCol κc m (S.site l) z)) +
        ∑' j : ℕ, ((Real.exp (-(9000 * j)) : ℝ) : ℂ) *
          bilinC (S.gradCol κc m (S.site k) z)
            (indMulC (S.Ωl j) (S.gradCol κc m (S.site l) z)))) +
      if k = l then (S.srcErr (S.site k) : ℂ) else 0 := by
  have hc : ∀ m, S.gradCol κc m (S.site k) (starRingEnd ℂ z) =
      conjL2 (S.gradCol κc m (S.site k) z) := fun m => h.gradCol_conj m (site_mem k) hz
  simp only [UtU, Matrix.of_apply, hc, bilinC_def]

theorem NtN_apply {z : ℂ} (hz : z ∈ bandRect (Scales.d₀' S.g)) (k l : Fin S.nAct) :
    S.NtN κc z k l = ∑ j ∈ S.active,
      bilinC (S.nCol κc j (S.site k) z) (S.nCol κc j (S.site l) z) := by
  rw [NtN, Matrix.of_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [h.nCol_conj (site_mem k) hz, bilinC_def]

theorem PtP_apply {z : ℂ} (hz : z ∈ bandRect (Scales.d₀' S.g)) (k l : Fin S.nAct) :
    S.PtP κc z k l = ∑ j ∈ S.slow,
      bilinC (S.pCol κc j (S.site k) z) (S.pCol κc j (S.site l) z) := by
  rw [PtP, Matrix.of_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [h.pCol_conj j (site_mem k) hz, bilinC_def]

/-! #### Holomorphy -/

theorem Qm_holo : DifferentiableOn ℂ (S.Qm κc) (bandRect (Scales.d₀' S.g)) := by
  refine differentiableOn_matrix fun k l => ?_
  refine DifferentiableOn.congr ?_ fun z hz => h.Qm_apply hz k l
  by_cases hkl : k = l
  · exact (differentiableOn_const 0).congr fun z _ => ite_eq_left hkl
  · exact ((DifferentiableOn.bilinC (isOpen_bandRect _) (h.src_holo _ (site_mem k))
      ((differentiableOn_freeResC_band h.d_le).clm_apply
        (h.src_holo _ (site_mem l)))).const_mul _).congr fun z _ => ite_eq_right hkl

theorem Fm_entry_holo (lam : ℝ) (k l : Fin S.nAct) :
    DifferentiableOn ℂ (fun z => S.Fm lam κc z k l) (bandRect (Scales.d₀' S.g)) := by
  refine DifferentiableOn.congr ?_ fun z hz => h.Fm_apply lam hz k l
  exact (DifferentiableOn.bilinC (isOpen_bandRect _) (h.src_holo _ (site_mem k))
    (((differentiableOn_freeResC_band h.d_le).sub
      (differentiableOn_fastResC_band h.d_le S.qb)).clm_apply
        (h.src_holo _ (site_mem l)))).const_mul _

theorem UtU_entry_holo [Fintype ι] (k l : Fin S.nAct) :
    DifferentiableOn ℂ (fun z => S.UtU κc z k l) (bandRect (Scales.d₀' S.g)) := by
  obtain ⟨B, hB⟩ := h.norm_gradCol_le
  refine DifferentiableOn.congr ?_ fun z hz => h.UtU_apply hz k l
  refine DifferentiableOn.add (DifferentiableOn.fun_sum fun m _ => DifferentiableOn.add ?_ ?_)
    (differentiableOn_const _)
  · exact DifferentiableOn.bilinC (isOpen_bandRect _) (h.gradCol_holo m (site_mem k))
      ((differentiableOn_const _).clm_apply (h.gradCol_holo m (site_mem l)))
  · refine Complex.differentiableOn_tsum_of_summable_norm
      (u := fun j : ℕ => Real.exp (-(9000 * j)) * (B * B))
      (summable_exp_neg_nine_thousand_mul.mul_right _) (fun j => ?_) (isOpen_bandRect _)
      (fun j w hw => ?_)
    · exact (DifferentiableOn.bilinC (isOpen_bandRect _) (h.gradCol_holo m (site_mem k))
        ((differentiableOn_const _).clm_apply (h.gradCol_holo m (site_mem l)))).const_mul _
    · have hk := hB m _ (site_mem k) w hw
      have hl := hB m _ (site_mem l) w hw
      have hB0 : 0 ≤ B := (norm_nonneg _).trans hk
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
      refine (norm_bilinC_le _ _).trans (mul_le_mul hk ?_ (norm_nonneg _) hB0)
      calc ‖indMulC (S.Ωl j) (S.gradCol κc m (S.site l) w)‖
          ≤ ‖indMulC (S.Ωl j)‖ * ‖S.gradCol κc m (S.site l) w‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * B := mul_le_mul (norm_indMulC_le _) hl (norm_nonneg _) zero_le_one
        _ = B := one_mul B

theorem NtN_entry_holo (k l : Fin S.nAct) :
    DifferentiableOn ℂ (fun z => S.NtN κc z k l) (bandRect (Scales.d₀' S.g)) := by
  refine DifferentiableOn.congr ?_ fun z hz => h.NtN_apply hz k l
  exact DifferentiableOn.fun_sum fun j hj => DifferentiableOn.bilinC (isOpen_bandRect _)
    (h.nCol_holo hj (site_mem k)) (h.nCol_holo hj (site_mem l))

theorem PtP_entry_holo (k l : Fin S.nAct) :
    DifferentiableOn ℂ (fun z => S.PtP κc z k l) (bandRect (Scales.d₀' S.g)) := by
  refine DifferentiableOn.congr ?_ fun z hz => h.PtP_apply hz k l
  exact DifferentiableOn.fun_sum fun j _ => DifferentiableOn.bilinC (isOpen_bandRect _)
    (h.pCol_holo j (site_mem k)) (h.pCol_holo j (site_mem l))

omit h in
theorem J₀m_apply [Fintype ι] (lam : ℝ) (z : ℂ) (k l : Fin S.nAct) :
    S.J₀m lam κc z k l =
      -((2 * Real.pi : ℝ) : ℂ) * S.Fm lam κc z k l +
        ((κc.CJ * Real.exp (-(κc.cJ * Scales.K S.g)) : ℝ) : ℂ) * S.UtU κc z k l +
        (κc.CJ : ℂ) * S.NtN κc z k l + ((κc.CJ / Scales.d₀' S.g : ℝ) : ℂ) * S.PtP κc z k l +
        (κc.CI : ℂ) * Matrix.diagonal (fun k => (S.innerW (S.site k) : ℂ)) k l := by
  simp only [J₀m, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

theorem J₀m_holo [Fintype ι] (lam : ℝ) :
    DifferentiableOn ℂ (S.J₀m lam κc) (bandRect (Scales.d₀' S.g)) := by
  refine differentiableOn_matrix fun k l => ?_
  refine DifferentiableOn.congr ?_ fun z _ => J₀m_apply lam z k l
  exact (((((h.Fm_entry_holo lam k l).const_mul _).add ((h.UtU_entry_holo k l).const_mul _)).add
    ((h.NtN_entry_holo k l).const_mul _)).add ((h.PtP_entry_holo k l).const_mul _)).add
      (differentiableOn_const _)

theorem lamSrc_holo (lam : ℝ) {i : ι} (hi : i ∈ S.active) :
    DifferentiableOn ℂ (S.lamSrc lam κc i) (bandRect (Scales.d₀' S.g)) :=
  (h.src_holo i hi).sub ((((differentiableOn_const _).clm_apply
    ((differentiableOn_fastResC_band h.d_le S.qb).clm_apply (h.src_holo i hi)))).const_smul
      (lam : ℂ))

/-! #### Symmetry -/

theorem Qm_symm {z : ℂ} (hz : z ∈ bandRect (Scales.d₀' S.g)) : (S.Qm κc z)ᵀ = S.Qm κc z := by
  ext k l
  rw [Matrix.transpose_apply, h.Qm_apply hz, h.Qm_apply hz]
  by_cases hkl : k = l
  · subst hkl; rfl
  · rw [ite_eq_right (Ne.symm hkl), ite_eq_right hkl,
      bilinC_comm_of_transpose (ElimCol.transpose_freeResC _)]

theorem Fm_symm (lam : ℝ) {z : ℂ} (hz : z ∈ bandRect (Scales.d₀' S.g)) :
    (S.Fm lam κc z)ᵀ = S.Fm lam κc z := by
  ext k l
  rw [Matrix.transpose_apply, h.Fm_apply lam hz, h.Fm_apply lam hz,
    bilinC_comm_of_transpose (transpose_freeResC_sub_fastResC _ _)]

theorem UtU_symm [Fintype ι] {z : ℂ} (hz : z ∈ bandRect (Scales.d₀' S.g)) :
    (S.UtU κc z)ᵀ = S.UtU κc z := by
  ext k l
  rw [Matrix.transpose_apply, h.UtU_apply hz, h.UtU_apply hz]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun m _ => ?_) ?_
  · rw [bilinC_comm_of_transpose (transpose_indMulC _)]
    exact congrArg₂ (· + ·) rfl
      (tsum_congr fun j => by rw [bilinC_comm_of_transpose (transpose_indMulC _)])
  · by_cases hkl : k = l
    · subst hkl; rfl
    · rw [ite_eq_right (Ne.symm hkl), ite_eq_right hkl]

theorem NtN_symm {z : ℂ} (hz : z ∈ bandRect (Scales.d₀' S.g)) :
    (S.NtN κc z)ᵀ = S.NtN κc z := by
  ext k l
  rw [Matrix.transpose_apply, h.NtN_apply hz, h.NtN_apply hz]
  exact Finset.sum_congr rfl fun j _ => bilinC_comm _ _

theorem PtP_symm {z : ℂ} (hz : z ∈ bandRect (Scales.d₀' S.g)) :
    (S.PtP κc z)ᵀ = S.PtP κc z := by
  ext k l
  rw [Matrix.transpose_apply, h.PtP_apply hz, h.PtP_apply hz]
  exact Finset.sum_congr rfl fun j _ => bilinC_comm _ _

theorem J₀m_symm [Fintype ι] (lam : ℝ) {z : ℂ} (hz : z ∈ bandRect (Scales.d₀' S.g)) :
    (S.J₀m lam κc z)ᵀ = S.J₀m lam κc z := by
  simp only [J₀m, Matrix.transpose_add, Matrix.transpose_smul, Matrix.diagonal_transpose,
    h.Fm_symm lam hz, h.UtU_symm hz, h.NtN_symm hz, h.PtP_symm hz]

/-! #### Conjugation -/

theorem lamSrc_conj (lam : ℝ) {i : ι} (hi : i ∈ S.active) {z : ℂ}
    (hz : z ∈ bandRect (Scales.d₀' S.g)) :
    S.lamSrc lam κc i (starRingEnd ℂ z) = conjL2 (S.lamSrc lam κc i z) := by
  rw [lamSrc, lamSrc, h.src_conj i hi z hz, exp_two_mul_conj, ← conjL2_fastResC, map_sub,
    conjL2_smul, Complex.conj_ofReal, conjL2_mulL2C]
  simp only [Complex.conj_ofReal]

end AnalyticHyp

theorem Qm_conj (z : ℂ) : S.Qm κc (starRingEnd ℂ z) = (S.Qm κc z)ᴴ := by
  ext k l
  rw [Matrix.conjTranspose_apply, Complex.star_def]
  simp only [Qm, Matrix.of_apply]
  by_cases hkl : k = l
  · subst hkl; simp
  · rw [ite_eq_right hkl, ite_eq_right (Ne.symm hkl), Complex.conj_conj, map_mul,
      Complex.conj_ofReal,
      inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right, adjoint_freeResC,
      exp_two_mul_conj]

theorem Fm_conj (lam : ℝ) (z : ℂ) : S.Fm lam κc (starRingEnd ℂ z) = (S.Fm lam κc z)ᴴ := by
  ext k l
  rw [Matrix.conjTranspose_apply, Complex.star_def]
  simp only [Fm, Matrix.of_apply]
  rw [Complex.conj_conj, map_mul, Complex.conj_ofReal, inner_conj_symm,
    ← ContinuousLinearMap.adjoint_inner_right, adjoint_freeResC_sub_fastResC, exp_two_mul_conj]

theorem UtU_conj [Fintype ι] (z : ℂ) : S.UtU κc (starRingEnd ℂ z) = (S.UtU κc z)ᴴ := by
  ext k l
  rw [Matrix.conjTranspose_apply, Complex.star_def]
  simp only [UtU, Matrix.of_apply, Complex.conj_conj, map_add, map_sum, map_mul,
    Complex.conj_ofReal, Complex.conj_tsum, inner_conj_symm, inner_indMulC_left]
  congr 1
  by_cases hkl : k = l
  · subst hkl; simp
  · simp [hkl, Ne.symm hkl]

theorem NtN_conj (z : ℂ) : S.NtN κc (starRingEnd ℂ z) = (S.NtN κc z)ᴴ := by
  ext k l
  rw [Matrix.conjTranspose_apply, Complex.star_def]
  simp only [NtN, Matrix.of_apply, Complex.conj_conj, map_sum, inner_conj_symm]

theorem PtP_conj (z : ℂ) : S.PtP κc (starRingEnd ℂ z) = (S.PtP κc z)ᴴ := by
  ext k l
  rw [Matrix.conjTranspose_apply, Complex.star_def]
  simp only [PtP, Matrix.of_apply, Complex.conj_conj, map_sum, inner_conj_symm]

theorem J₀m_conj [Fintype ι] (lam : ℝ) (z : ℂ) :
    S.J₀m lam κc (starRingEnd ℂ z) = (S.J₀m lam κc z)ᴴ := by
  have hd : star (fun k : Fin S.nAct => (S.innerW (S.site k) : ℂ)) =
      fun k => (S.innerW (S.site k) : ℂ) := by
    funext k
    rw [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
  simp only [J₀m, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.diagonal_conjTranspose, hd, Fm_conj, UtU_conj, NtN_conj, PtP_conj, star_neg,
    Complex.star_def, Complex.conj_ofReal]

/-- **The analytic fields of the band data**, from the facts about the active sources. -/
theorem AnalyticHyp.analyticFields [Fintype ι] (h : S.AnalyticHyp κc) (lam : ℝ) :
    (S.bandData lam κc).AnalyticFields where
  Q_holo := h.Qm_holo
  J₀_holo := h.J₀m_holo lam
  Q_symm := fun _ hz => h.Qm_symm hz
  J₀_symm := fun _ hz => h.J₀m_symm lam hz
  Q_conj := fun z _ => Qm_conj z
  J₀_conj := fun z _ => J₀m_conj lam z
  Q_diag := fun z k => by
    change S.Qm κc z k k = 0
    rw [Qm, Matrix.of_apply, ite_eq_left rfl]
  src_holo := fun k => h.lamSrc_holo lam (site_mem k)
  src_conj := fun k _ hz => h.lamSrc_conj lam (site_mem k) hz

end BandSites

end LTSmallExp.Comparison
