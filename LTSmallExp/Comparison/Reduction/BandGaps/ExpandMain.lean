import LTSmallExp.Comparison.Reduction.BandGaps.ExpandDefs

/-!
# The gaps of the band form: the expansion of the main energy

Under `GapHyp`, the main source is `Φ + ν + s_R`, the penalty of an active well input is
`c_i²‖a_i‖² + 2c_i⟪a_i, e_i⟫ + ‖e_i‖²`, and `2π(⟪Φ, G_k Φ⟫ − Σ c_i²‖a_i‖²) = cᵀ(D + Q)c`
(`actIn_self`, `Qm_re`). In `2⟪ν, G_k Φ⟫ = 2Σ_k c_k⟪ν, u_k⟫` the same-site neutral pairings are
`⟪e_i, a_i⟫` (`actIn_neutral`) and cancel the cross terms of the penalty; the other-site
pairings are `⟪√Ŷ_i u_k, e_i⟫ = (√m̂_i/2π)⟪N_{i i_k}, e_i⟫` (`e_i ⊥ √Ŷ_i`) at active and
`(√m̂_j/2π)⟪P_{j i_k}, f_j⟫` at slow sites, and `⟪√D_m u_k, f_M⟫` for `D_m`.
-/

open MeasureTheory
open scoped InnerProductSpace

noncomputable section

namespace LTSmallExp.Comparison.BandGaps

open LTFixedRank (L2)

variable {ι : Type*} [Fintype ι] (S : BandSites ι) {κc : BandConsts} {x : ℝ}

namespace MainExpansion

/-! ### Bookkeeping -/

omit [Fintype ι] in
theorem actCoef_apply (i : ι) (f : BandSrc ι) :
    S.actCoef κc x i f = (S.xiMean κc x i)⁻¹ * ⟪S.wellDir i, BandSrc.pW f i⟫_ℝ := rfl

omit [Fintype ι] in
theorem Φc_apply (f : BandSrc ι) (k : Fin S.nAct) :
    S.Φc κc x f k = S.actCoef κc x (S.site k) f := rfl

omit [Fintype ι] in
theorem site_mem (k : Fin S.nAct) : S.site k ∈ S.active := (S.enum k).2

omit [Fintype ι] in
/-- Sums over the enumeration of the active sites. -/
theorem sum_site {M : Type*} [AddCommMonoid M] (F : ι → M) :
    ∑ k, F (S.site k) = ∑ i ∈ S.active, F i :=
  (Equiv.sum_comp S.enum (fun i : ↥S.active => F i.1)).trans (Finset.sum_coe_sort S.active F)

theorem mulSqrt_apply (W : Plane → ℝ) (v : L2) :
    mulSqrt W v = bddMulL2 (fun y => Real.sqrt (W y)) v := rfl

/-- The symmetry of `G_k`. -/
theorem inner_resolventL_comm (u v : L2) :
    ⟪u, resolventL x v⟫_ℝ = ⟪v, resolventL x u⟫_ℝ :=
  (real_inner_comm _ _).trans (inner_resolvent_comm (Real.exp_pos x) v u)

/-- The quadratic form of `G_k` at a sum of three sources. -/
theorem inner_resolventL_add_three (u v w : L2) :
    ⟪u + v + w, resolventL x (u + v + w)⟫_ℝ =
      ⟪u, resolventL x u⟫_ℝ + 2 * ⟪u, resolventL x v⟫_ℝ + ⟪v, resolventL x v⟫_ℝ +
        2 * ⟪w, resolventL x u⟫_ℝ + 2 * ⟪v, resolventL x w⟫_ℝ + ⟪w, resolventL x w⟫_ℝ := by
  simp only [map_add, inner_add_left, inner_add_right]
  linear_combination inner_resolventL_comm (x := x) v u + inner_resolventL_comm (x := x) u w +
    inner_resolventL_comm (x := x) w v

theorem div_two_pi_mul (a b : ℝ) : a / (2 * Real.pi) * (2 * Real.pi * b) = a * b := by
  have := Real.pi_pos.ne'
  field_simp

/-! ### One well -/

open LTFixedRank (toL2Fun complexL2)

omit [Fintype ι] in
theorem wellOK {ν β : ℝ} {i : ι} (W : BandWell S.g ν β (S.t i) S.κ (S.x i) (S.C i) (S.σ i)) :
    WellOK (S.bs (S.Y i)) :=
  ⟨W.meas, W.nonneg, W.bddY, W.integrableY, W.massY_pos⟩

theorem sqrt_eq_mul_sqrt_dens {Y : Plane → ℝ} (hY : WellOK Y) (y : Plane) :
    Real.sqrt (Y y) = Real.sqrt (mass Y) * Real.sqrt (dens Y y) := by
  rw [← Real.sqrt_mul hY.mass_pos.le, dens, mul_div_cancel₀ _ hY.mass_pos.ne']

/-- `⟪√Y u, v⟫ = √m ⟪√μ u, v⟫` for `m = ∫Y`, `μ = Y/m`. -/
theorem inner_sqrtMul_eq {Y : Plane → ℝ} (hY : WellOK Y) (u v : L2) :
    ⟪bddMulL2 (fun y => Real.sqrt (Y y)) u, v⟫_ℝ =
      Real.sqrt (mass Y) * ⟪bddMulL2 (fun y => Real.sqrt (dens Y y)) u, v⟫_ℝ := by
  obtain ⟨B, hB⟩ := hY.bdd
  obtain ⟨B', hB'⟩ := hY.dens_bdd
  rw [inner_bddMulL2_left (measurable_sqrt hY.meas) (abs_sqrt_le hB),
    inner_bddMulL2_left (measurable_sqrt (OneSiteGaps.measurable_dens hY.meas))
      (abs_sqrt_le hB'), ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  rw [sqrt_eq_mul_sqrt_dens hY y]
  ring

/-- `√m ⟪√μ, v⟫ = ⟪v, √Y⟫`. -/
theorem inner_sqrtDens_eq {Y : Plane → ℝ} (hY : WellOK Y) (v : L2) :
    Real.sqrt (mass Y) * ⟪toL2Fun (fun y => Real.sqrt (dens Y y)), v⟫_ℝ =
      ⟪v, toL2Fun fun y => Real.sqrt (Y y)⟫_ℝ := by
  rw [real_inner_comm v, inner_wellDir (OneSiteGaps.measurable_dens hY.meas)
      (dens_nonneg hY.nonneg hY.mass_pos) (hY.integrable.div_const _),
    inner_wellDir hY.meas hY.nonneg hY.integrable, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  rw [sqrt_eq_mul_sqrt_dens hY y]
  ring

/-- For `e ⊥ √Y`: `⟪u, √Y e⟫ = (√m/2π)⟪2π(√μ u − (∫u dμ)√μ), e⟫`. -/
theorem inner_sqrtMul_neutral {Y : Plane → ℝ} (hY : WellOK Y) (u e : L2)
    (he : ⟪e, toL2Fun fun y => Real.sqrt (Y y)⟫_ℝ = 0) :
    ⟪u, bddMulL2 (fun y => Real.sqrt (Y y)) e⟫_ℝ =
      Real.sqrt (mass Y) / (2 * Real.pi) * ⟪(2 * Real.pi) •
        (bddMulL2 (fun y => Real.sqrt (dens Y y)) u -
          (∫ y, u y ∂siteMeasure Y) • toL2Fun fun y => Real.sqrt (dens Y y)), e⟫_ℝ := by
  obtain ⟨B, hB⟩ := hY.bdd
  have h2 := inner_sqrtDens_eq hY e
  rw [he] at h2
  rw [← inner_bddMulL2_comm (measurable_sqrt hY.meas) (abs_sqrt_le hB), inner_sqrtMul_eq hY,
    real_inner_smul_left, div_two_pi_mul, inner_sub_left, real_inner_smul_left]
  linear_combination (∫ y, u y ∂siteMeasure Y) * h2

/-! ### The pairings of the fields `u_k` with the complementary sources -/

section Pairings

variable {ν β γA γS γM εoff ηR : ℝ} (H : GapHyp S κc ν β x γA γS γM εoff ηR) (f : BandSrc ι)
include H

/-- The neutral part is orthogonal to the well: `⟪e_i, √Ŷ_i⟫ = 0`. -/
theorem inner_neut_wellDir {i : ι} (hi : i ∈ S.active) :
    ⟪neut S κc x f i, S.wellDir i⟫_ℝ = 0 := by
  have h1 := inner_actIn_wellDir S H.vec (H.wellA i hi) (H.near i hi)
  have h2 := (H.xiMean_pos i hi).ne'
  rw [neut, inner_sub_left, real_inner_smul_left, h1, actCoef_apply,
    real_inner_comm (S.wellDir i)]
  field_simp
  ring

open Classical in
/-- `⟪u_k, √Ŷ_i e_i⟫` at an active site `i`: `⟪a_i, e_i⟫` at the site of `k` (`actIn_neutral`),
`(√m̂_i/2π)⟪N_{i i_k}, e_i⟫` at the other sites. -/
theorem inner_uK_neut {i : ι} (hi : i ∈ S.active) (k : Fin S.nAct) :
    ⟪uK S κc x k, mulSqrt (S.bs (S.Y i)) (neut S κc x f i)⟫_ℝ =
      (if S.site k = i then ⟪S.actIn κc x i, neut S κc x f i⟫_ℝ else 0) +
        Real.sqrt (mass (S.bs (S.Y i))) / (2 * Real.pi) *
          ⟪nColR S i (S.site k) (uK S κc x k), neut S κc x f i⟫_ℝ := by
  have he := inner_neut_wellDir S H f hi
  by_cases hki : S.site k = i
  · subst hki
    rw [ite_eq_left rfl, nColR, ite_eq_left rfl, inner_zero_left, mul_zero, add_zero]
    exact (real_inner_comm _ _).trans
      ((actIn_neutral S H.vec (H.wellA _ hi) (H.near _ hi) _ he).trans (real_inner_comm _ _))
  · rw [ite_eq_right hki, zero_add, nColR, ite_eq_right (Ne.symm hki)]
    exact inner_sqrtMul_neutral (wellOK S (H.wellA i hi)) _ _ he

/-- `⟪u, √Ŷ_j f_j⟫ = (√m̂_j/2π)⟪P_j u, f_j⟫` at a slow site `j`. -/
theorem inner_sqrtMul_slow {j : ι} (hj : j ∈ S.slow) (u : L2) :
    ⟪u, mulSqrt (S.bs (S.Y j)) (BandSrc.pW f j)⟫_ℝ =
      Real.sqrt (mass (S.bs (S.Y j))) / (2 * Real.pi) * ⟪pColR S j u, BandSrc.pW f j⟫_ℝ := by
  have hY := wellOK S (H.wellS j hj)
  obtain ⟨B, hB⟩ := hY.bdd
  rw [mulSqrt_apply, ← inner_bddMulL2_comm (measurable_sqrt hY.meas) (abs_sqrt_le hB),
    inner_sqrtMul_eq hY, pColR, real_inner_smul_left, div_two_pi_mul]

end Pairings

/-! ### The source `Φ` of the active scalars -/

omit [Fintype ι] in
theorem resolventL_phiSrc (f : BandSrc ι) :
    resolventL x (phiSrc S κc x f) = ∑ k, S.Φc κc x f k • uK S κc x k := by
  rw [phiSrc, map_sum]
  simp only [map_smul]
  rfl

section Phi

variable {ν β γA γS γM εoff ηR : ℝ} (H : GapHyp S κc ν β x γA γS γM εoff ηR) (f : BandSrc ι)
include H

/-- `⟪G_k Φ, √Ŷ_i e_i⟫ = c_i⟪a_i, e_i⟫ + (√m̂_i/2π)⟪N_i c, e_i⟫` at an active site `i`. -/
theorem inner_resolventL_phiSrc_neut {i : ι} (hi : i ∈ S.active) :
    ⟪resolventL x (phiSrc S κc x f), mulSqrt (S.bs (S.Y i)) (neut S κc x f i)⟫_ℝ =
      S.actCoef κc x i f * ⟪S.actIn κc x i, neut S κc x f i⟫_ℝ +
        Real.sqrt (mass (S.bs (S.Y i))) / (2 * Real.pi) *
          ⟪nVec S κc x f i, neut S κc x f i⟫_ℝ := by
  classical
  have h1 : ∑ k, S.Φc κc x f k *
      (if S.site k = i then ⟪S.actIn κc x i, neut S κc x f i⟫_ℝ else 0) =
      S.actCoef κc x i f * ⟪S.actIn κc x i, neut S κc x f i⟫_ℝ := by
    refine (sum_site S (fun j => S.actCoef κc x j f *
      (if j = i then ⟪S.actIn κc x i, neut S κc x f i⟫_ℝ else 0))).trans ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', ite_eq_left hi]
  rw [resolventL_phiSrc, sum_inner, nVec, sum_inner, Finset.mul_sum, ← h1,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [real_inner_smul_left, real_inner_smul_left, inner_uK_neut S H f hi k]
  ring

/-- `⟪G_k Φ, √Ŷ_j f_j⟫ = (√m̂_j/2π)⟪P_j c, f_j⟫` at a slow site `j`. -/
theorem inner_resolventL_phiSrc_slow {j : ι} (hj : j ∈ S.slow) :
    ⟪resolventL x (phiSrc S κc x f), mulSqrt (S.bs (S.Y j)) (BandSrc.pW f j)⟫_ℝ =
      Real.sqrt (mass (S.bs (S.Y j))) / (2 * Real.pi) * ⟪pVec S κc x f j, BandSrc.pW f j⟫_ℝ := by
  rw [resolventL_phiSrc, sum_inner, pVec, sum_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [real_inner_smul_left, real_inner_smul_left, inner_sqrtMul_slow S H f hj]
  ring

/-- `⟪G_k Φ, √D_m f_M⟫ = ⟪√D_m G_k Φ, f_M⟫`. -/
theorem inner_resolventL_phiSrc_mid :
    ⟪resolventL x (phiSrc S κc x f), mulSqrt S.midPiece (BandSrc.pM f)⟫_ℝ =
      ⟪mulSqrt S.midPiece (resolventL x (phiSrc S κc x f)), BandSrc.pM f⟫_ℝ := by
  obtain ⟨B, hB⟩ := H.M_bdd
  exact (inner_bddMulL2_comm (measurable_sqrt H.M_meas) (abs_sqrt_le hB) _ _).symm

/-- `2⟪Φ, G_k ν⟫ = 2Σ_i c_i⟪a_i, e_i⟫` plus the scalar couplings. -/
theorem inner_phiSrc_nuSrc :
    2 * ⟪phiSrc S κc x f, resolventL x (nuSrc S κc x f)⟫_ℝ =
      2 * ∑ i ∈ S.active, S.actCoef κc x i f * ⟪S.actIn κc x i, neut S κc x f i⟫_ℝ +
        scalCoup S κc x f := by
  have hc : ⟪phiSrc S κc x f, resolventL x (nuSrc S κc x f)⟫_ℝ =
      ⟪resolventL x (phiSrc S κc x f), nuSrc S κc x f⟫_ℝ :=
    (inner_resolventL_comm _ _).trans (real_inner_comm _ _)
  rw [hc, nuSrc, inner_add_right, inner_add_right, _root_.inner_sum, _root_.inner_sum,
    Finset.sum_congr rfl fun i hi => inner_resolventL_phiSrc_neut S H f hi,
    Finset.sum_congr rfl fun j hj => inner_resolventL_phiSrc_slow S H f hj,
    inner_resolventL_phiSrc_mid S H f, Finset.sum_add_distrib, scalCoup]
  ring

/-- The entries `2π⟪φ_k, G_k φ_l⟫`: `2π‖a_i‖² + z_i − x` on the diagonal (`actIn_self`), `Q_kl`
off the diagonal. -/
theorem two_pi_inner_phiK (k l : Fin S.nAct) :
    2 * Real.pi * ⟪phiK S κc x k, resolventL x (phiK S κc x l)⟫_ℝ =
      (if k = l then 2 * Real.pi * ‖S.actIn κc x (S.site k)‖ ^ 2 +
        (Real.log (S.pl (S.site k) / S.κ) - x) else 0) + (S.Qm κc x k l).re := by
  have hφ : ∀ m, S.actSrc κc (S.site m) x = complexL2 (phiK S κc x m) := fun m =>
    actSrc_eq S H.vec (H.wellA _ (site_mem S m)) (H.near _ (site_mem S m))
  rw [Qm_re S hφ k l]
  split_ifs with hkl
  · subst hkl
    have h := actIn_self S H.vec (H.wellA _ (site_mem S k)) (H.near _ (site_mem S k))
    have h' : ⟪phiK S κc x k, resolventL x (phiK S κc x k)⟫_ℝ -
        ‖S.actIn κc x (S.site k)‖ ^ 2 =
        (Real.log (S.pl (S.site k) / S.κ) - x) / (2 * Real.pi) := by
      rw [← real_inner_self_eq_norm_sq, H.pl_eq _ (site_mem S k)]
      exact h
    have hπ := Real.pi_pos
    field_simp at h'
    linarith
  · rw [zero_add]
    rfl

/-- `2π⟪Φ, G_k Φ⟫ = 2πΣ_i c_i²‖a_i‖² + cᵀ(D + Q)c`. -/
theorem inner_phiSrc_self :
    2 * Real.pi * ⟪phiSrc S κc x f, resolventL x (phiSrc S κc x f)⟫_ℝ =
      2 * Real.pi * ∑ i ∈ S.active, S.actCoef κc x i f ^ 2 * ‖S.actIn κc x i‖ ^ 2 +
        diagQ S κc x f + offQ S κc x f := by
  have hΦ : 2 * Real.pi * ⟪phiSrc S κc x f, resolventL x (phiSrc S κc x f)⟫_ℝ =
      ∑ k, ∑ l, S.Φc κc x f k * S.Φc κc x f l *
        (2 * Real.pi * ⟪phiK S κc x k, resolventL x (phiK S κc x l)⟫_ℝ) := by
    rw [phiSrc, map_sum, sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [_root_.inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, real_inner_smul_left, real_inner_smul_right]
    ring
  have hA := sum_site S (fun i => S.actCoef κc x i f ^ 2 * ‖S.actIn κc x i‖ ^ 2)
  rw [hΦ, ← hA, diagQ, offQ, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [two_pi_inner_phiK S H, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Φc_apply]
  ring

/-- The main source is `Φ + ν + s_R`. -/
theorem mainSrc_eq :
    S.mainSrc f = phiSrc S κc x f + nuSrc S κc x f + mulSqrt S.resPiece (BandSrc.pR f) := by
  classical
  have h1 : ∀ i, mulSqrt (S.bs (S.Y i)) (BandSrc.pW f i) =
      S.actCoef κc x i f • mulSqrt (S.bs (S.Y i)) (S.actIn κc x i) +
        mulSqrt (S.bs (S.Y i)) (neut S κc x f i) := fun i => by
    have h : BandSrc.pW f i = S.actCoef κc x i f • S.actIn κc x i + neut S κc x f i := by
      rw [neut]
      abel
    rw [h, map_add, map_smul]
  have hΦ : phiSrc S κc x f =
      ∑ i ∈ S.active, S.actCoef κc x i f • mulSqrt (S.bs (S.Y i)) (S.actIn κc x i) :=
    sum_site S fun i => S.actCoef κc x i f • mulSqrt (S.bs (S.Y i)) (S.actIn κc x i)
  rw [BandSites.mainSrc, Finset.sum_union H.disj,
    Finset.sum_congr (rfl : S.active = S.active) fun i _ => h1 i, Finset.sum_add_distrib, ← hΦ,
    nuSrc]
  abel

/-- The penalty of the main variables: `‖f_i‖² = c_i²‖a_i‖² + 2c_i⟪a_i, e_i⟫ + ‖e_i‖²` at the
active sites. -/
theorem mainPen_eq :
    S.mainPen f = ∑ i ∈ S.active, S.actCoef κc x i f ^ 2 * ‖S.actIn κc x i‖ ^ 2 +
      2 * ∑ i ∈ S.active, S.actCoef κc x i f * ⟪S.actIn κc x i, neut S κc x f i⟫_ℝ +
      S.compNorm κc x f + ‖BandSrc.pR f‖ ^ 2 := by
  classical
  have h1 : ∀ i, ‖BandSrc.pW f i‖ ^ 2 = S.actCoef κc x i f ^ 2 * ‖S.actIn κc x i‖ ^ 2 +
      2 * (S.actCoef κc x i f * ⟪S.actIn κc x i, neut S κc x f i⟫_ℝ) +
        ‖neut S κc x f i‖ ^ 2 := fun i => by
    have h : BandSrc.pW f i = S.actCoef κc x i f • S.actIn κc x i + neut S κc x f i := by
      rw [neut]
      abel
    rw [h, norm_add_sq_real, norm_smul, real_inner_smul_left, mul_pow, Real.norm_eq_abs, sq_abs]
  have hc : S.compNorm κc x f = ∑ i ∈ S.active, ‖neut S κc x f i‖ ^ 2 +
      ∑ j ∈ S.slow, ‖BandSrc.pW f j‖ ^ 2 + ‖BandSrc.pM f‖ ^ 2 := rfl
  rw [BandSites.mainPen, Finset.sum_union H.disj, hc,
    Finset.sum_congr (rfl : S.active = S.active) fun i _ => h1 i, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

end Phi

end MainExpansion

/-- **The expansion of the main energy**: `cᵀ(D + Q)c` plus `2π` times the scalar couplings,
the complementary energy `⟪ν, G_k ν⟫ − ‖f‖²`, the residual couplings and the residual energy. -/
theorem mainEnergy_eq {ν β γA γS γM εoff ηR : ℝ} (H : GapHyp S κc ν β x γA γS γM εoff ηR)
    (f : BandSrc ι) :
    S.mainEnergy x f = diagQ S κc x f + offQ S κc x f + 2 * Real.pi *
      (scalCoup S κc x f +
        (⟪nuSrc S κc x f, resolventL x (nuSrc S κc x f)⟫_ℝ - S.compNorm κc x f) +
        2 * ⟪mulSqrt S.resPiece (BandSrc.pR f), resolventL x (phiSrc S κc x f)⟫_ℝ +
        2 * ⟪nuSrc S κc x f, S.resU x f⟫_ℝ + S.resNormSq x f - ‖BandSrc.pR f‖ ^ 2) := by
  have hU : S.resU x f = resolventL x (mulSqrt S.resPiece (BandSrc.pR f)) := rfl
  have hN : S.resNormSq x f = ⟪mulSqrt S.resPiece (BandSrc.pR f),
      resolventL x (mulSqrt S.resPiece (BandSrc.pR f))⟫_ℝ := rfl
  rw [BandSites.mainEnergy, MainExpansion.mainSrc_eq S H f,
    MainExpansion.inner_resolventL_add_three, MainExpansion.mainPen_eq S H f, hN, hU]
  linear_combination MainExpansion.inner_phiSrc_self S H f +
    2 * Real.pi * MainExpansion.inner_phiSrc_nuSrc S H f

end LTSmallExp.Comparison.BandGaps
