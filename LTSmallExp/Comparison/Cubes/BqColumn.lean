import LTSmallExp.Comparison.Cubes.BqData
import LTSmallExp.Comparison.Cubes.BqPiece

/-!
# The columns of a band have the column bounds

(paper, lines 1404–1414.) For band data `BandSites.BqData κc C`, an active site `i` and `z` in the
band rectangle, the band-unit field `U = û_i(z)` and the band-unit pole field
`P(y) = u_i^*(y/κ)` have the column bounds `ColBounds g a a' B x̂_i U P` with
`a = Re e^z ∈ [9/10, 11/10]`, `a' = k₁(Ŷ_i) ≤ 11/10` and `B = 3000 C g^{−C}`:

* `|U| ≤ C L(a|y − x̂_i|)` for `|y − x̂_i| ≥ 5`, and `|U| ≤ Cg^{−C} ≤ B L(a|y − x̂_i|)` nearer,
  since `3000 L(v) ≥ 1` for `0 ≤ v ≤ 11/2`;
* the bounds on unit squares of `SiteFieldBounds.sobolev`, at `z` for `U` and at the pole
  `log a'` for `P = Re û_i(log a')` (`|∇P| ≤ |∇û_i(log a')|` almost everywhere);
* `P ≥ C⁻¹ L(a'|y − x̂_i|)` (`SiteFieldBounds.poleField_ge`).

Also `B_q u_k(z) = B_q U` (`bqCol_eq`): the active field is `U` almost everywhere.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

noncomputable section

namespace LTSmallExp.Comparison

open CubesBq

/-! ### Numbers -/

theorem one_le_mul_Lfun {v : ℝ} (hv : 0 ≤ v) (hv1 : v ≤ 11 / 2) : 1 ≤ 3000 * Lfun v := by
  have he : Real.exp 6 ≤ 729 := by
    have h := Real.exp_one_lt_d9
    have e6 : Real.exp 6 = Real.exp 1 ^ 6 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [e6]
    calc Real.exp 1 ^ 6 ≤ 2.7182818286 ^ 6 := pow_le_pow_left₀ (Real.exp_pos 1).le h.le 6
      _ ≤ 729 := by norm_num
  have h1 : Real.exp (-6) ≤ Real.exp (-v) := Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (-6) * Real.exp 6 = 1 := by rw [← Real.exp_add]; simp
  have h3 : Real.sqrt (1 + v) ≤ 3 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith
  have h4 : 0 < Real.sqrt (1 + v) := Real.sqrt_pos.2 (by linarith)
  rw [Lfun, mul_div_assoc', le_div_iff₀ h4]
  nlinarith [Real.exp_pos (-6), Real.exp_pos 6]

theorem re_exp_bounds {d : ℝ} (hd : d ≤ 1 / 25) {z : ℂ} (hz : z ∈ bandRect d) :
    9 / 10 ≤ (Complex.exp z).re ∧ (Complex.exp z).re ≤ 11 / 10 := by
  obtain ⟨hre, him⟩ := hz
  have hre' := abs_lt.1 hre
  have him' := abs_lt.1 him
  have hd0 : 0 ≤ d := by linarith [abs_nonneg z.re]
  rw [Complex.exp_re]
  have hc := Real.one_sub_sq_div_two_le_cos (x := z.im)
  have hc1 := Real.cos_le_one z.im
  have hlo := Real.add_one_le_exp z.re
  have hhi := Real.abs_exp_sub_one_sub_id_le (x := z.re) (by rw [abs_le]; constructor <;> linarith)
  have hhi' := (abs_le.1 hhi).2
  have hsq : z.im ^ 2 ≤ (7 / 10 * d) ^ 2 := by nlinarith
  have hsq' : z.re ^ 2 ≤ (7 / 10 * d) ^ 2 := by nlinarith
  have hep := Real.exp_pos z.re
  constructor
  · have hc' : 99 / 100 ≤ Real.cos z.im := by nlinarith
    nlinarith
  · have : Real.exp z.re ≤ 11 / 10 := by nlinarith
    nlinarith

namespace BandSites.BqData

variable {ι : Type*} {S : BandSites ι} {κc : BandConsts} {C : ℝ}

theorem pole_le (hD : S.BqData κc C) {i : ι} (hi : i ∈ S.active) :
    pole (S.bs (S.Y i)) ≤ 11 / 10 := by
  have hp := hD.pole_pos i hi
  have hm := (abs_le.1 (hD.mark i hi)).2
  have hd := hD.d_le
  have hd0 : 0 ≤ Scales.d₀' S.g := by
    linarith [abs_nonneg (Real.log (pole (S.bs (S.Y i)))), hD.mark i hi]
  have hm2 := abs_le.1 (hD.mark i hi)
  have hhi := Real.abs_exp_sub_one_sub_id_le (x := Real.log (pole (S.bs (S.Y i))))
    (by rw [abs_le]; constructor <;> linarith)
  rw [Real.exp_log hp] at hhi
  have hhi' := (abs_le.1 hhi).2
  have hsq : Real.log (pole (S.bs (S.Y i))) ^ 2 ≤ (2 / 25) ^ 2 := by nlinarith
  nlinarith

/-- The constant `B = 3000 C g^{−C}` of the column bounds of a band. -/
def colB (g C : ℝ) : ℝ := 3000 * C * g ^ (-C)

theorem lintegral_unitSquare_ofReal_le {f : Plane → ℝ} (hf : AEStronglyMeasurable f volume)
    (hf0 : ∀ y, 0 ≤ f y) {M : ℝ} (hM : ∀ y, f y ≤ M) (n : Fin 2 → ℤ) {b : ℝ}
    (h : ∫ y in unitSquare n, f y ≤ b) :
    ∫⁻ y in unitSquare n, ENNReal.ofReal (f y) ≤ ENNReal.ofReal b := by
  have hi : IntegrableOn f (unitSquare n) :=
    Measure.integrableOn_of_bounded (by rw [Oneside.volume_unitSquare]; simp) hf (M := M)
      (ae_of_all _ fun y => by rw [Real.norm_of_nonneg (hf0 y)]; exact hM y)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun y => hf0 y)]
  exact ENNReal.ofReal_le_ofReal h

/-- **The column bounds of an active site** with `a = Re e^z`, `a' = k₁(Ŷ_i)`,
`B = 3000 C g^{−C}`. -/
theorem colBounds (hD : S.BqData κc C) (hC : 1 ≤ C) {i : ι} (hi : i ∈ S.active) {z : ℂ}
    (hz : z ∈ bandRect (Scales.d₀' S.g)) :
    ColBounds S.g (Complex.exp z).re (pole (S.bs (S.Y i))) (colB S.g C) (S.xb i)
      ((S.bandVec hD.vec i).field z) (fun y => S.poleField κc i (S.κ⁻¹ • y)) := by
  have hB := hD.fields i hi
  have hz' := hB.disk hz
  have hg := hD.g_pos
  have hg1 : S.g ≤ 1 := by linarith [hD.g_le]
  have hp0 : (0 : ℝ) ≤ 2 + S.g := by linarith
  obtain ⟨hlo, hhi⟩ := re_exp_bounds hD.d_le hz
  have ha' := hD.pole_pos i hi
  have hgC : 1 ≤ S.g ^ (-C) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg hg1 (by linarith)
  have hCg : 0 < C * S.g ^ (-C) := by positivity
  have hCB : C * S.g ^ (-C) ≤ colB S.g C := by unfold colB; nlinarith
  have hCB' : C ≤ colB S.g C := le_trans (by nlinarith) hCB
  set z₀ : ℂ := ((Real.log (pole (S.bs (S.Y i))) : ℝ) : ℂ) with hz₀def
  have hz₀ : z₀ ∈ siteDisk (S.bs (S.Y i)) (κc.ρ / 2) := mem_ball_self (half_pos hB.rho_pos)
  have hre₀ : (Complex.exp z₀).re = pole (S.bs (S.Y i)) := by
    rw [hz₀def, ← Complex.ofReal_exp, Complex.ofReal_re, Real.exp_log ha']
  have hPeq : (fun y => S.poleField κc i (S.κ⁻¹ • y)) =
      fun y => ((S.bandVec hD.vec i).field z₀ y).re := by
    funext y
    rw [← S.bandVec_poleField hD.vec i y]
    rfl
  obtain ⟨KU, hKU⟩ := hB.lipschitz hz'
  obtain ⟨K₀, hK₀⟩ := hB.lipschitz hz₀
  have hlipP : LipschitzWith (‖Complex.reCLM‖₊ * K₀)
      (fun y => ((S.bandVec hD.vec i).field z₀ y).re) :=
    Complex.reCLM.lipschitzWith.comp hK₀
  have hmono : ∀ v : ℝ, 0 ≤ v → ENNReal.ofReal ((C * S.g ^ (-C) * Lfun v) ^ (2 + S.g)) ≤
      ENNReal.ofReal ((colB S.g C * Lfun v) ^ (2 + S.g)) := fun v _ =>
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
      (mul_nonneg hCg.le (OneSiteKernel.Lfun_nonneg _))
      (mul_le_mul_of_nonneg_right hCB (OneSiteKernel.Lfun_nonneg _)) hp0)
  refine
    { rate_nonneg := by linarith
      rate'_nonneg := ha'.le
      B_pos := by unfold colB; positivity
      lip_U := ⟨KU, hKU⟩
      lip_P := ⟨_, hPeq ▸ hlipP⟩
      U_le := fun y => ?_
      U_sq := fun n => ?_
      P_sq := fun n => ?_
      P_ge := fun y => ?_ }
  · by_cases h5 : 5 ≤ dist y (S.xb i)
    · exact (hB.far z hz' y h5).1.trans
        (mul_le_mul_of_nonneg_right hCB' (OneSiteKernel.Lfun_nonneg _))
    · replace h5 := not_le.1 h5
      have hv0 : 0 ≤ (Complex.exp z).re * dist y (S.xb i) :=
        mul_nonneg (by linarith) dist_nonneg
      have hv1 : (Complex.exp z).re * dist y (S.xb i) ≤ 11 / 2 := by
        nlinarith [dist_nonneg (x := y) (y := S.xb i)]
      have h3 := one_le_mul_Lfun hv0 hv1
      calc ‖(S.bandVec hD.vec i).field z y‖ ≤ C * S.g ^ (-C) := hB.sup z hz' y
        _ ≤ C * S.g ^ (-C) * (3000 * Lfun ((Complex.exp z).re * dist y (S.xb i))) :=
            le_mul_of_one_le_right hCg.le h3
        _ = colB S.g C * Lfun ((Complex.exp z).re * dist y (S.xb i)) := by unfold colB; ring
  · refine (lintegral_unitSquare_ofReal_le ?_ (fun y => add_nonneg (Real.rpow_nonneg
      (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))
      (M := (C * S.g ^ (-C)) ^ (2 + S.g) + (KU : ℝ) ^ (2 + S.g)) (fun y => ?_) n
      (hB.sobolev z hz' n)).trans (hmono _ (mul_nonneg (by linarith) infDist_nonneg))
    · exact ((hKU.continuous.norm.measurable.pow_const _).add
        ((measurable_fderiv ℝ _).norm.pow_const _)).aestronglyMeasurable
    · exact add_le_add (Real.rpow_le_rpow (norm_nonneg _) (hB.sup z hz' y) hp0)
        (Real.rpow_le_rpow (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ hKU) hp0)
  · have hs := hB.sobolev z₀ hz₀ n
    rw [hre₀] at hs
    have hae : ∀ᵐ y, ‖fderiv ℝ (fun y => S.poleField κc i (S.κ⁻¹ • y)) y‖ ≤
        ‖fderiv ℝ ((S.bandVec hD.vec i).field z₀) y‖ := by
      filter_upwards [hK₀.ae_differentiableAt (μ := volume)] with y hy
      rw [hPeq]
      have hd : HasFDerivAt (fun y => ((S.bandVec hD.vec i).field z₀ y).re)
          (Complex.reCLM.comp (fderiv ℝ ((S.bandVec hD.vec i).field z₀) y)) y :=
        Complex.reCLM.hasFDerivAt.comp y hy.hasFDerivAt
      rw [hd.fderiv]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [Complex.reCLM_norm, one_mul]
    calc ∫⁻ y in unitSquare n,
          ENNReal.ofReal (‖fderiv ℝ (fun y => S.poleField κc i (S.κ⁻¹ • y)) y‖ ^ (2 + S.g))
        ≤ ∫⁻ y in unitSquare n, ENNReal.ofReal
            (‖(S.bandVec hD.vec i).field z₀ y‖ ^ (2 + S.g) +
              ‖fderiv ℝ ((S.bandVec hD.vec i).field z₀) y‖ ^ (2 + S.g)) := by
          refine lintegral_mono_ae (ae_restrict_of_ae ?_)
          filter_upwards [hae] with y hy
          refine ENNReal.ofReal_le_ofReal ?_
          have := Real.rpow_le_rpow (norm_nonneg _) hy hp0
          linarith [Real.rpow_nonneg (norm_nonneg ((S.bandVec hD.vec i).field z₀ y)) (2 + S.g)]
      _ ≤ ENNReal.ofReal ((C * S.g ^ (-C) *
            Lfun (pole (S.bs (S.Y i)) * infDist (S.xb i) (unitSquare n))) ^ (2 + S.g)) := by
          refine lintegral_unitSquare_ofReal_le ?_ (fun y => add_nonneg (Real.rpow_nonneg
            (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))
            (M := (C * S.g ^ (-C)) ^ (2 + S.g) + (K₀ : ℝ) ^ (2 + S.g)) (fun y => ?_) n hs
          · exact ((hK₀.continuous.norm.measurable.pow_const _).add
              ((measurable_fderiv ℝ _).norm.pow_const _)).aestronglyMeasurable
          · exact add_le_add (Real.rpow_le_rpow (norm_nonneg _) (hB.sup z₀ hz₀ y) hp0)
              (Real.rpow_le_rpow (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ hK₀) hp0)
      _ ≤ _ := hmono _ (mul_nonneg ha'.le infDist_nonneg)
  · refine le_trans ?_ (hB.poleField_ge y)
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (by linarith) hCB')
      (OneSiteKernel.Lfun_nonneg _)

/-- The column `B_q u_k(z)` is `B_q` of the band-unit field of the site. -/
theorem bqCol_eq [Fintype ι] (hD : S.BqData κc C) (k : Fin S.nAct) {z : ℂ}
    (hz : z ∈ bandRect (Scales.d₀' S.g)) :
    S.bqCol κc k z = FastF.bqVec S.qb (toL2CFun ((S.bandVec hD.vec (S.site k)).field z)) := by
  have hi : S.site k ∈ S.active := (S.enum k).2
  have hB := hD.fields _ hi
  have hz' := hB.disk hz
  show FastF.bqVec S.qb (S.actField κc (S.site k) z) = _
  congr 1
  rw [toL2CFun_eq (hB.memLp_field hz')]
  exact Lp.ext ((hB.actField_ae_eq hz').trans (MemLp.coeFn_toLp _).symm)

end BandSites.BqData

end LTSmallExp.Comparison
