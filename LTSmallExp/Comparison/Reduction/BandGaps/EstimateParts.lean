import LTSmallExp.Comparison.Reduction.BandGaps.ExpandDefs

/-!
# The gaps of the band form: the estimates of the complementary variables

Under `GapHyp`, at the source `f`:
* the complementary energy is at most `−γA Σ‖e_i‖² − γS Σ‖f_j‖² − γM‖f_M‖² + εoff ‖f‖²`
  (`nu_energy_le`: the off-site bound and the gaps);
* the scalar couplings cost a quarter of the gaps against `C NᵀN + (C/d)PᵀP + C_I diag(I_i)`
  (`scalCoup_le`), since `m̂_j ≤ 8πg` and `∫D_m U² ≤ C' Σ I_i c_i²`;
* the exterior couplings `2⟪ν, u⟫` cost a quarter of the gaps against the variances of `u` at
  the active sites, `∫u² dμ_j` at the slow sites and `∫D_m u²` (`nu_res_le`); for `e ⊥ √W`,
  `⟪√W e, u⟫ = ⟪e, √W(u − ∫u dμ_W)⟫` and `‖√W(u − m)‖² = m(W) ∫(u − m)² dμ_W`.
-/

open MeasureTheory
open scoped InnerProductSpace

noncomputable section

namespace LTSmallExp.Comparison.BandGaps.Est

open LTFixedRank (L2 toL2Fun)

/-! ### Elementary inequalities -/

/-- `2⟪u, v⟫ ≤ ε‖u‖² + ε⁻¹‖v‖²`. -/
theorem two_inner_le_eps {ε : ℝ} (hε : 0 < ε) (u v : L2) :
    2 * ⟪u, v⟫_ℝ ≤ ε * ‖u‖ ^ 2 + ε⁻¹ * ‖v‖ ^ 2 := by
  have h1 := real_inner_le_norm u v
  have h2 : 0 ≤ ε⁻¹ * (ε * ‖u‖ - ‖v‖) ^ 2 := mul_nonneg (inv_nonneg.2 hε.le) (sq_nonneg _)
  have h3 : ε⁻¹ * (ε * ‖u‖ - ‖v‖) ^ 2 = ε * ‖u‖ ^ 2 - 2 * (‖u‖ * ‖v‖) + ε⁻¹ * ‖v‖ ^ 2 := by
    field_simp
    ring
  linarith

/-- `2a⟪N, e⟫ ≤ ε‖e‖² + ε⁻¹a²‖N‖²`. -/
theorem two_mul_inner_le_eps (a : ℝ) {ε : ℝ} (hε : 0 < ε) (N e : L2) :
    2 * (a * ⟪N, e⟫_ℝ) ≤ ε * ‖e‖ ^ 2 + ε⁻¹ * (a ^ 2 * ‖N‖ ^ 2) := by
  have h := two_inner_le_eps hε e (a • N)
  rw [real_inner_smul_right, real_inner_comm, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h
  exact h

/-- `‖√W u‖² = ∫ W u²`. -/
theorem norm_sq_sqrtMul {W : Plane → ℝ} (hWm : Measurable W) (hW0 : ∀ y, 0 ≤ W y)
    (hWb : ∃ B, ∀ y, W y ≤ B) (u : L2) :
    ‖bddMulL2 (fun y => Real.sqrt (W y)) u‖ ^ 2 = ∫ y, W y * u y ^ 2 := by
  obtain ⟨B, hB⟩ := hWb
  rw [norm_sq_L2]
  refine integral_congr_ae ?_
  filter_upwards [FastRes.coeFn_bddMulL2 hWm.sqrt (FastRes.abs_sqrt_le_of_le hB) u] with y hy
  rw [hy, mul_pow, Real.sq_sqrt (hW0 y)]

/-- `‖√W u − m√W‖² = ∫ W (u − m)²`. -/
theorem norm_sq_sqrtMul_sub {W : Plane → ℝ} (hW : WellOK W) (u : L2) (m : ℝ) :
    ‖bddMulL2 (fun y => Real.sqrt (W y)) u - m • toL2Fun (fun y => Real.sqrt (W y))‖ ^ 2 =
      ∫ y, W y * (u y - m) ^ 2 := by
  obtain ⟨B, hB⟩ := hW.bdd
  have hmem := OneSiteGaps.memLp_sqrt hW.meas hW.nonneg hW.integrable
  rw [norm_sq_L2]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (bddMulL2 (fun y => Real.sqrt (W y)) u)
      (m • toL2Fun (fun y => Real.sqrt (W y))),
    FastRes.coeFn_bddMulL2 hW.meas.sqrt (FastRes.abs_sqrt_le_of_le hB) u,
    Lp.coeFn_smul m (toL2Fun (fun y => Real.sqrt (W y))), coeFn_toL2Fun_of hmem]
    with y h1 h2 h3 h4
  rw [h1, Pi.sub_apply, h2, h3, Pi.smul_apply, h4, smul_eq_mul]
  calc (Real.sqrt (W y) * u y - m * Real.sqrt (W y)) ^ 2 =
      Real.sqrt (W y) ^ 2 * (u y - m) ^ 2 := by ring
    _ = W y * (u y - m) ^ 2 := by rw [Real.sq_sqrt (hW.nonneg y)]

/-- `∫ W (u − m)² = m(W) ∫ (u − m)² dμ_W`. -/
theorem integral_mul_sq_eq {W : Plane → ℝ} (hW : WellOK W) (h : Plane → ℝ) :
    ∫ y, W y * h y ^ 2 = mass W * ∫ y, h y ^ 2 ∂siteMeasure W := by
  rw [OneSiteGaps.integral_sq_siteMeasure hW.meas hW.nonneg hW.mass_pos h]
  field_simp [hW.mass_pos.ne']

/-- For `e ⊥ √W`: `2⟪√W e, u⟫ ≤ ε‖e‖² + ε⁻¹ m(W) ∫(u − ∫u dμ_W)² dμ_W`. -/
theorem two_inner_sqrtMul_neutral_le {W : Plane → ℝ} (hW : WellOK W) {ε : ℝ} (hε : 0 < ε)
    (e u : L2) (he : ⟪e, toL2Fun (fun y => Real.sqrt (W y))⟫_ℝ = 0) :
    2 * ⟪bddMulL2 (fun y => Real.sqrt (W y)) e, u⟫_ℝ ≤ ε * ‖e‖ ^ 2 +
      ε⁻¹ * (mass W * ∫ y, (u y - ∫ y', u y' ∂siteMeasure W) ^ 2 ∂siteMeasure W) := by
  obtain ⟨B, hB⟩ := hW.bdd
  have hc : ⟪bddMulL2 (fun y => Real.sqrt (W y)) e, u⟫_ℝ =
      ⟪e, bddMulL2 (fun y => Real.sqrt (W y)) u -
        (∫ y', u y' ∂siteMeasure W) • toL2Fun (fun y => Real.sqrt (W y))⟫_ℝ := by
    rw [inner_sub_right, real_inner_smul_right, he, mul_zero, sub_zero,
      FastRes.inner_bddMulL2_comm hW.meas.sqrt (FastRes.abs_sqrt_le_of_le hB)]
  rw [hc, ← integral_mul_sq_eq hW, ← norm_sq_sqrtMul_sub hW]
  exact two_inner_le_eps hε _ _

/-- `2⟪√W e, u⟫ ≤ ε‖e‖² + ε⁻¹ m(W) ∫u² dμ_W`. -/
theorem two_inner_sqrtMul_le {W : Plane → ℝ} (hW : WellOK W) {ε : ℝ} (hε : 0 < ε) (e u : L2) :
    2 * ⟪bddMulL2 (fun y => Real.sqrt (W y)) e, u⟫_ℝ ≤ ε * ‖e‖ ^ 2 +
      ε⁻¹ * (mass W * ∫ y, u y ^ 2 ∂siteMeasure W) := by
  obtain ⟨B, hB⟩ := hW.bdd
  rw [FastRes.inner_bddMulL2_comm hW.meas.sqrt (FastRes.abs_sqrt_le_of_le hB),
    ← integral_mul_sq_eq hW, ← norm_sq_sqrtMul hW.meas hW.nonneg hW.bdd]
  exact two_inner_le_eps hε _ _

/-- `2⟪√M e, u⟫ ≤ ε‖e‖² + ε⁻¹ ∫M u²`. -/
theorem two_inner_sqrtMul_le' {M : Plane → ℝ} (hMm : Measurable M) (hM0 : ∀ y, 0 ≤ M y)
    (hMb : ∃ B, ∀ y, M y ≤ B) {ε : ℝ} (hε : 0 < ε) (e u : L2) :
    2 * ⟪bddMulL2 (fun y => Real.sqrt (M y)) e, u⟫_ℝ ≤ ε * ‖e‖ ^ 2 +
      ε⁻¹ * ∫ y, M y * u y ^ 2 := by
  obtain ⟨B, hB⟩ := hMb
  rw [FastRes.inner_bddMulL2_comm hMm.sqrt (FastRes.abs_sqrt_le_of_le hB),
    ← norm_sq_sqrtMul hMm hM0 ⟨B, hB⟩]
  exact two_inner_le_eps hε _ _

/-- A column coupling against a quarter of the gap `γ`: for `0 < m(W) ≤ 8πg`,
`2π · 2(√m(W)/2π)⟪N, e⟫ ≤ 2π(γ/4)‖e‖² + (16g/γ)‖N‖²`. -/
theorem col_coup_le {m g γ : ℝ} (hm0 : 0 < m) (hm : m ≤ 8 * Real.pi * g) (hγ : 0 < γ)
    (N e : L2) :
    2 * Real.pi * (2 * (Real.sqrt m / (2 * Real.pi) * ⟪N, e⟫_ℝ)) ≤
      2 * Real.pi * (γ / 4 * ‖e‖ ^ 2) + 16 * g / γ * ‖N‖ ^ 2 := by
  have hpi := Real.pi_pos
  have h1 := two_mul_inner_le_eps (Real.sqrt m / (2 * Real.pi)) (ε := γ / 4) (by positivity) N e
  have ha : (Real.sqrt m / (2 * Real.pi)) ^ 2 = m / (4 * Real.pi ^ 2) := by
    rw [div_pow, Real.sq_sqrt hm0.le]
    ring
  rw [ha] at h1
  have h2 : 2 * Real.pi * ((γ / 4)⁻¹ * (m / (4 * Real.pi ^ 2) * ‖N‖ ^ 2)) =
      2 * m / (Real.pi * γ) * ‖N‖ ^ 2 := by
    field_simp
  have h3 : 2 * m / (Real.pi * γ) ≤ 16 * g / γ := by
    rw [div_le_div_iff₀ (by positivity) hγ]
    nlinarith
  have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
  rw [mul_add, h2] at h4
  have h5 := mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖N‖)
  linarith

/-! ### One band -/

variable {ι : Type*} [Fintype ι] (S : BandSites ι) {κc : BandConsts} {x : ℝ}
  {ν β γA γS γM εoff ηR : ℝ}

omit [Fintype ι] in
theorem wellOK_of {i : ι} (W : BandWell S.g ν β (S.t i) S.κ (S.x i) (S.C i) (S.σ i)) :
    WellOK (S.bs (S.Y i)) :=
  ⟨W.meas, W.nonneg, W.bddY, W.integrableY, W.massY_pos⟩

/-- The neutral part of an active well input is orthogonal to `√Ŷ_i`. -/
theorem neut_perp (H : GapHyp S κc ν β x γA γS γM εoff ηR) (f : BandSrc ι) {i : ι}
    (hi : i ∈ S.active) : ⟪neut S κc x f i, S.wellDir i⟫_ℝ = 0 := by
  have h1 := inner_actIn_wellDir S H.vec (H.wellA i hi) (H.near i hi)
  have h2 := (H.xiMean_pos i hi).ne'
  have hc : S.actCoef κc x i f = (S.xiMean κc x i)⁻¹ * ⟪S.wellDir i, BandSrc.pW f i⟫_ℝ := rfl
  rw [neut, inner_sub_left, real_inner_smul_left, h1, hc, real_inner_comm (BandSrc.pW f i)]
  field_simp
  ring

/-- `G_k Φ = Σ_{active} c_i u_i`. -/
theorem resolvent_phiSrc (H : GapHyp S κc ν β x γA γS γM εoff ηR) (f : BandSrc ι) :
    resolventL x (phiSrc S κc x f) =
      ∑ i ∈ S.active, S.actCoef κc x i f • reL2 (S.actField κc i x) := by
  rw [phiSrc, map_sum]
  have hk : ∀ k, resolventL x (S.Φc κc x f k • phiK S κc x k) =
      (fun i : ↥S.active => S.actCoef κc x i.1 f • reL2 (S.actField κc i.1 x)) (S.enum k) :=
    fun k => by
      rw [map_smul]
      exact congrArg _
        (reL2_actField S H.vec (H.wellA _ (S.enum k).2) (H.near _ (S.enum k).2)).symm
  simp_rw [hk]
  exact (Equiv.sum_comp S.enum _).trans
    (Finset.sum_coe_sort S.active fun i => S.actCoef κc x i f • reL2 (S.actField κc i x))

open Classical in
/-- **The complementary energy**: the off-site bound and the gaps. -/
theorem nu_energy_le (H : GapHyp S κc ν β x γA γS γM εoff ηR) (f : BandSrc ι) :
    ⟪nuSrc S κc x f, resolventL x (nuSrc S κc x f)⟫_ℝ - S.compNorm κc x f ≤
      -(γA * ∑ i ∈ S.active, ‖neut S κc x f i‖ ^ 2) -
        γS * ∑ j ∈ S.slow, ‖BandSrc.pW f j‖ ^ 2 - γM * ‖BandSrc.pM f‖ ^ 2 +
        εoff * S.compNorm κc x f := by
  have hS : ∀ j ∈ S.slow, j ∉ S.active := fun j hj hja => Finset.disjoint_left.1 H.disj hja hj
  have hoff := H.offsite
    (fun a => if a ∈ S.active then neut S κc x f a else BandSrc.pW f a) (BandSrc.pM f)
  have hsplit : ∀ F : L2 → ℝ,
      ∑ a ∈ S.active ∪ S.slow, F (if a ∈ S.active then neut S κc x f a else BandSrc.pW f a) =
        ∑ i ∈ S.active, F (neut S κc x f i) + ∑ j ∈ S.slow, F (BandSrc.pW f j) := fun F => by
    rw [Finset.sum_union H.disj]
    congr 1
    · exact Finset.sum_congr rfl fun i hi => by rw [ite_eq_left hi]
    · exact Finset.sum_congr rfl fun j hj => by rw [ite_eq_right (hS j hj)]
  have hsrc : ∑ a ∈ S.active ∪ S.slow,
      mulSqrt (S.bs (S.Y a)) (if a ∈ S.active then neut S κc x f a else BandSrc.pW f a) =
        ∑ i ∈ S.active, mulSqrt (S.bs (S.Y i)) (neut S κc x f i) +
          ∑ j ∈ S.slow, mulSqrt (S.bs (S.Y j)) (BandSrc.pW f j) := by
    rw [Finset.sum_union H.disj]
    congr 1
    · exact Finset.sum_congr rfl fun i hi => by rw [ite_eq_left hi]
    · exact Finset.sum_congr rfl fun j hj => by rw [ite_eq_right (hS j hj)]
  have hen : ∑ a ∈ S.active ∪ S.slow,
      ⟪mulSqrt (S.bs (S.Y a)) (if a ∈ S.active then neut S κc x f a else BandSrc.pW f a),
        resolventL x (mulSqrt (S.bs (S.Y a))
          (if a ∈ S.active then neut S κc x f a else BandSrc.pW f a))⟫_ℝ =
        ∑ i ∈ S.active, ⟪mulSqrt (S.bs (S.Y i)) (neut S κc x f i),
            resolventL x (mulSqrt (S.bs (S.Y i)) (neut S κc x f i))⟫_ℝ +
          ∑ j ∈ S.slow, ⟪mulSqrt (S.bs (S.Y j)) (BandSrc.pW f j),
            resolventL x (mulSqrt (S.bs (S.Y j)) (BandSrc.pW f j))⟫_ℝ := by
    rw [Finset.sum_union H.disj]
    congr 1
    · exact Finset.sum_congr rfl fun i hi => by rw [ite_eq_left hi]
    · exact Finset.sum_congr rfl fun j hj => by rw [ite_eq_right (hS j hj)]
  have hν : nuSrc S κc x f = ∑ a ∈ S.active ∪ S.slow,
      mulSqrt (S.bs (S.Y a)) (if a ∈ S.active then neut S κc x f a else BandSrc.pW f a) +
        mulSqrt S.midPiece (BandSrc.pM f) := by
    rw [hsrc]
    rfl
  rw [← hν, hen, hsplit fun v => ‖v‖ ^ 2] at hoff
  have hA : ∑ i ∈ S.active, ⟪mulSqrt (S.bs (S.Y i)) (neut S κc x f i),
      resolventL x (mulSqrt (S.bs (S.Y i)) (neut S κc x f i))⟫_ℝ ≤
        ∑ i ∈ S.active, (1 - γA) * ‖neut S κc x f i‖ ^ 2 :=
    Finset.sum_le_sum fun i hi => H.gapA i hi _ (neut_perp S H f hi)
  have hSl : ∑ j ∈ S.slow, ⟪mulSqrt (S.bs (S.Y j)) (BandSrc.pW f j),
      resolventL x (mulSqrt (S.bs (S.Y j)) (BandSrc.pW f j))⟫_ℝ ≤
        ∑ j ∈ S.slow, (1 - γS) * ‖BandSrc.pW f j‖ ^ 2 :=
    Finset.sum_le_sum fun j hj => H.gapS j hj _
  have hM := H.gapM (BandSrc.pM f)
  rw [← Finset.mul_sum] at hA hSl
  have hcn : S.compNorm κc x f = ∑ i ∈ S.active, ‖neut S κc x f i‖ ^ 2 +
      ∑ j ∈ S.slow, ‖BandSrc.pW f j‖ ^ 2 + ‖BandSrc.pM f‖ ^ 2 := rfl
  rw [hcn]
  linarith

/-- **The scalar couplings** against a quarter of the gaps and `C NᵀN + (C/d)PᵀP + C_I diag(I_i)`.
-/
theorem scalCoup_le (H : GapHyp S κc ν β x γA γS γM εoff ηR) {CJ Ag : ℝ} (hγA : 0 < γA)
    (hγS : 0 < γS) (hγM : 1 / 2 ≤ γM) (hCJA : 16 * S.g / γA ≤ CJ)
    (hCJS : 16 * S.g / γS ≤ CJ / Scales.d₀' S.g) (hAg : 16 * Real.pi * Ag ≤ 1)
    (hCI : 0 < κc.CI)
    (hinner : ∃ C' : ℝ, C' ≤ Ag * κc.CI ∧ ∀ cc : ι → ℝ,
      ∫ y, S.midPiece y *
          ((∑ i ∈ S.active, cc i • reL2 (S.actField κc i x) : L2) : Plane → ℝ) y ^ 2 ≤
        C' * ∑ i ∈ S.active, S.innerW i * cc i ^ 2)
    (f : BandSrc ι) :
    2 * Real.pi * scalCoup S κc x f ≤
      CJ * ∑ j ∈ S.active, ‖nVec S κc x f j‖ ^ 2 +
        CJ / Scales.d₀' S.g * ∑ j ∈ S.slow, ‖pVec S κc x f j‖ ^ 2 +
        κc.CI * ∑ i ∈ S.active, S.innerW i * S.actCoef κc x i f ^ 2 +
        2 * Real.pi * (γA / 4 * ∑ i ∈ S.active, ‖neut S κc x f i‖ ^ 2 +
          γS / 4 * ∑ j ∈ S.slow, ‖BandSrc.pW f j‖ ^ 2 + γM / 4 * ‖BandSrc.pM f‖ ^ 2) := by
  have hpi := Real.pi_pos
  have hAct : ∀ i ∈ S.active,
      2 * Real.pi * (2 * (Real.sqrt (mass (S.bs (S.Y i))) / (2 * Real.pi) *
        ⟪nVec S κc x f i, neut S κc x f i⟫_ℝ)) ≤
      2 * Real.pi * (γA / 4 * ‖neut S κc x f i‖ ^ 2) + CJ * ‖nVec S κc x f i‖ ^ 2 := by
    intro i hi
    have W := H.wellA i hi
    have h := col_coup_le (m := mass (S.bs (S.Y i))) (g := S.g) W.massY_pos W.massY_le hγA
      (nVec S κc x f i) (neut S κc x f i)
    have h' := mul_le_mul_of_nonneg_right hCJA (sq_nonneg ‖nVec S κc x f i‖)
    linarith
  have hSl : ∀ j ∈ S.slow,
      2 * Real.pi * (2 * (Real.sqrt (mass (S.bs (S.Y j))) / (2 * Real.pi) *
        ⟪pVec S κc x f j, BandSrc.pW f j⟫_ℝ)) ≤
      2 * Real.pi * (γS / 4 * ‖BandSrc.pW f j‖ ^ 2) +
        CJ / Scales.d₀' S.g * ‖pVec S κc x f j‖ ^ 2 := by
    intro j hj
    have W := H.wellS j hj
    have h := col_coup_le (m := mass (S.bs (S.Y j))) (g := S.g) W.massY_pos W.massY_le hγS
      (pVec S κc x f j) (BandSrc.pW f j)
    have h' := mul_le_mul_of_nonneg_right hCJS (sq_nonneg ‖pVec S κc x f j‖)
    linarith
  have hAct' := Finset.sum_le_sum hAct
  have hSl' := Finset.sum_le_sum hSl
  have e1 : ∑ i ∈ S.active, 2 * Real.pi * (2 * (Real.sqrt (mass (S.bs (S.Y i))) /
      (2 * Real.pi) * ⟪nVec S κc x f i, neut S κc x f i⟫_ℝ)) =
      2 * Real.pi * (2 * ∑ i ∈ S.active, Real.sqrt (mass (S.bs (S.Y i))) / (2 * Real.pi) *
        ⟪nVec S κc x f i, neut S κc x f i⟫_ℝ) := by
    simp only [Finset.mul_sum]
  have e2 : ∑ i ∈ S.active, (2 * Real.pi * (γA / 4 * ‖neut S κc x f i‖ ^ 2) +
      CJ * ‖nVec S κc x f i‖ ^ 2) =
      2 * Real.pi * (γA / 4 * ∑ i ∈ S.active, ‖neut S κc x f i‖ ^ 2) +
        CJ * ∑ j ∈ S.active, ‖nVec S κc x f j‖ ^ 2 := by
    simp only [Finset.mul_sum, Finset.sum_add_distrib]
  have e3 : ∑ j ∈ S.slow, 2 * Real.pi * (2 * (Real.sqrt (mass (S.bs (S.Y j))) /
      (2 * Real.pi) * ⟪pVec S κc x f j, BandSrc.pW f j⟫_ℝ)) =
      2 * Real.pi * (2 * ∑ j ∈ S.slow, Real.sqrt (mass (S.bs (S.Y j))) / (2 * Real.pi) *
        ⟪pVec S κc x f j, BandSrc.pW f j⟫_ℝ) := by
    simp only [Finset.mul_sum]
  have e4 : ∑ j ∈ S.slow, (2 * Real.pi * (γS / 4 * ‖BandSrc.pW f j‖ ^ 2) +
      CJ / Scales.d₀' S.g * ‖pVec S κc x f j‖ ^ 2) =
      2 * Real.pi * (γS / 4 * ∑ j ∈ S.slow, ‖BandSrc.pW f j‖ ^ 2) +
        CJ / Scales.d₀' S.g * ∑ j ∈ S.slow, ‖pVec S κc x f j‖ ^ 2 := by
    simp only [Finset.mul_sum, Finset.sum_add_distrib]
  rw [e1, e2] at hAct'
  rw [e3, e4] at hSl'
  have hMid : 2 * Real.pi *
      (2 * ⟪mulSqrt S.midPiece (resolventL x (phiSrc S κc x f)), BandSrc.pM f⟫_ℝ) ≤
      2 * Real.pi * (γM / 4 * ‖BandSrc.pM f‖ ^ 2) +
        κc.CI * ∑ i ∈ S.active, S.innerW i * S.actCoef κc x i f ^ 2 := by
    obtain ⟨C', hC', hC'b⟩ := hinner
    obtain ⟨B, hB⟩ := H.M_bdd
    have h1 := two_inner_sqrtMul_le' H.M_meas H.M_nonneg ⟨B, hB⟩ (ε := γM / 4) (by positivity)
      (BandSrc.pM f) (resolventL x (phiSrc S κc x f))
    have hsym : ⟪mulSqrt S.midPiece (resolventL x (phiSrc S κc x f)), BandSrc.pM f⟫_ℝ =
        ⟪bddMulL2 (fun y => Real.sqrt (S.midPiece y)) (BandSrc.pM f),
          resolventL x (phiSrc S κc x f)⟫_ℝ := by
      rw [real_inner_comm]
      exact (FastRes.inner_bddMulL2_comm H.M_meas.sqrt (FastRes.abs_sqrt_le_of_le hB) _ _).symm
    have hint : ∫ y, S.midPiece y * (resolventL x (phiSrc S κc x f) : Plane → ℝ) y ^ 2 ≤
        C' * ∑ i ∈ S.active, S.innerW i * S.actCoef κc x i f ^ 2 := by
      rw [resolvent_phiSrc S H f]
      exact hC'b fun i => S.actCoef κc x i f
    have hII : 0 ≤ ∑ i ∈ S.active, S.innerW i * S.actCoef κc x i f ^ 2 :=
      Finset.sum_nonneg fun i hi => mul_nonneg (H.innerW_nonneg i hi) (sq_nonneg _)
    have hMU : 0 ≤ ∫ y, S.midPiece y * (resolventL x (phiSrc S κc x f) : Plane → ℝ) y ^ 2 :=
      integral_nonneg fun y => mul_nonneg (H.M_nonneg y) (sq_nonneg _)
    have hinv : (γM / 4)⁻¹ ≤ 8 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      linarith
    have h2 : (γM / 4)⁻¹ * ∫ y, S.midPiece y * (resolventL x (phiSrc S κc x f) : Plane → ℝ) y ^ 2
        ≤ 8 * (C' * ∑ i ∈ S.active, S.innerW i * S.actCoef κc x i f ^ 2) :=
      (mul_le_mul_of_nonneg_right hinv hMU).trans (by linarith)
    have h3 : C' * ∑ i ∈ S.active, S.innerW i * S.actCoef κc x i f ^ 2 ≤
        Ag * κc.CI * ∑ i ∈ S.active, S.innerW i * S.actCoef κc x i f ^ 2 :=
      mul_le_mul_of_nonneg_right hC' hII
    have h4 : 16 * Real.pi * Ag * (κc.CI * ∑ i ∈ S.active, S.innerW i * S.actCoef κc x i f ^ 2)
        ≤ 1 * (κc.CI * ∑ i ∈ S.active, S.innerW i * S.actCoef κc x i f ^ 2) :=
      mul_le_mul_of_nonneg_right hAg (mul_nonneg hCI.le hII)
    rw [hsym]
    nlinarith
  have hsc : 2 * Real.pi * scalCoup S κc x f =
      2 * Real.pi * (2 * ∑ i ∈ S.active, Real.sqrt (mass (S.bs (S.Y i))) / (2 * Real.pi) *
        ⟪nVec S κc x f i, neut S κc x f i⟫_ℝ) +
      2 * Real.pi * (2 * ∑ j ∈ S.slow, Real.sqrt (mass (S.bs (S.Y j))) / (2 * Real.pi) *
        ⟪pVec S κc x f j, BandSrc.pW f j⟫_ℝ) +
      2 * Real.pi *
        (2 * ⟪mulSqrt S.midPiece (resolventL x (phiSrc S κc x f)), BandSrc.pM f⟫_ℝ) := by
    rw [scalCoup]
    ring
  rw [hsc]
  linarith

/-- **The exterior couplings** `2⟪ν, u⟫` against a quarter of the gaps and the left side of (res).
-/
theorem nu_res_le (H : GapHyp S κc ν β x γA γS γM εoff ηR) (hg : 0 < S.g) (hγA : 0 < γA)
    (hγS : 0 < γS) (hγM : 1 / 2 ≤ γM) (f : BandSrc ι) :
    2 * ⟪nuSrc S κc x f, S.resU x f⟫_ℝ ≤
      γA / 4 * ∑ i ∈ S.active, ‖neut S κc x f i‖ ^ 2 +
        γS / 4 * ∑ j ∈ S.slow, ‖BandSrc.pW f j‖ ^ 2 + γM / 4 * ‖BandSrc.pM f‖ ^ 2 +
        (32 * Real.pi * S.g / γA + 32 * Real.pi * S.g / γS + 8) *
          ((∑ j ∈ S.slow, ∫ y, (resolventL x (mulSqrt S.resPiece (BandSrc.pR f)) :
              Plane → ℝ) y ^ 2 ∂siteMeasure (S.bs (S.Y j))) +
            (∑ j ∈ S.active, ∫ y, ((resolventL x (mulSqrt S.resPiece (BandSrc.pR f)) :
                Plane → ℝ) y -
              ∫ y', (resolventL x (mulSqrt S.resPiece (BandSrc.pR f)) : Plane → ℝ) y'
                ∂siteMeasure (S.bs (S.Y j))) ^ 2 ∂siteMeasure (S.bs (S.Y j))) +
            ∫ y, S.midPiece y *
              (resolventL x (mulSqrt S.resPiece (BandSrc.pR f)) : Plane → ℝ) y ^ 2) := by
  have hpi := Real.pi_pos
  show 2 * ⟪nuSrc S κc x f, resolventL x (mulSqrt S.resPiece (BandSrc.pR f))⟫_ℝ ≤ _
  generalize resolventL x (mulSqrt S.resPiece (BandSrc.pR f)) = u
  have hsplit : 2 * ⟪nuSrc S κc x f, u⟫_ℝ =
      ∑ i ∈ S.active, 2 * ⟪mulSqrt (S.bs (S.Y i)) (neut S κc x f i), u⟫_ℝ +
        ∑ j ∈ S.slow, 2 * ⟪mulSqrt (S.bs (S.Y j)) (BandSrc.pW f j), u⟫_ℝ +
        2 * ⟪mulSqrt S.midPiece (BandSrc.pM f), u⟫_ℝ := by
    rw [nuSrc, inner_add_left, inner_add_left, sum_inner, sum_inner]
    simp only [mul_add, Finset.mul_sum]
  have hA : ∀ i ∈ S.active, 2 * ⟪mulSqrt (S.bs (S.Y i)) (neut S κc x f i), u⟫_ℝ ≤
      γA / 4 * ‖neut S κc x f i‖ ^ 2 + 32 * Real.pi * S.g / γA *
        ∫ y, ((u : Plane → ℝ) y - ∫ y', (u : Plane → ℝ) y' ∂siteMeasure (S.bs (S.Y i))) ^ 2
          ∂siteMeasure (S.bs (S.Y i)) := by
    intro i hi
    have W := H.wellA i hi
    have h1 : 2 * ⟪mulSqrt (S.bs (S.Y i)) (neut S κc x f i), u⟫_ℝ ≤
        γA / 4 * ‖neut S κc x f i‖ ^ 2 + (γA / 4)⁻¹ * (mass (S.bs (S.Y i)) *
          ∫ y, ((u : Plane → ℝ) y - ∫ y', (u : Plane → ℝ) y' ∂siteMeasure (S.bs (S.Y i))) ^ 2
            ∂siteMeasure (S.bs (S.Y i))) :=
      two_inner_sqrtMul_neutral_le (wellOK_of S W) (by positivity) _ _ (neut_perp S H f hi)
    have hV : 0 ≤ ∫ y, ((u : Plane → ℝ) y -
        ∫ y', (u : Plane → ℝ) y' ∂siteMeasure (S.bs (S.Y i))) ^ 2 ∂siteMeasure (S.bs (S.Y i)) :=
      integral_nonneg fun y => sq_nonneg _
    have hm : mass (S.bs (S.Y i)) ≤ 8 * Real.pi * S.g := W.massY_le
    have h2 : (γA / 4)⁻¹ * mass (S.bs (S.Y i)) ≤ 32 * Real.pi * S.g / γA := by
      rw [inv_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hγA]
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hV
    linarith
  have hS : ∀ j ∈ S.slow, 2 * ⟪mulSqrt (S.bs (S.Y j)) (BandSrc.pW f j), u⟫_ℝ ≤
      γS / 4 * ‖BandSrc.pW f j‖ ^ 2 + 32 * Real.pi * S.g / γS *
        ∫ y, (u : Plane → ℝ) y ^ 2 ∂siteMeasure (S.bs (S.Y j)) := by
    intro j hj
    have W := H.wellS j hj
    have h1 : 2 * ⟪mulSqrt (S.bs (S.Y j)) (BandSrc.pW f j), u⟫_ℝ ≤
        γS / 4 * ‖BandSrc.pW f j‖ ^ 2 + (γS / 4)⁻¹ * (mass (S.bs (S.Y j)) *
          ∫ y, (u : Plane → ℝ) y ^ 2 ∂siteMeasure (S.bs (S.Y j))) :=
      two_inner_sqrtMul_le (wellOK_of S W) (by positivity) _ _
    have hV : 0 ≤ ∫ y, (u : Plane → ℝ) y ^ 2 ∂siteMeasure (S.bs (S.Y j)) :=
      integral_nonneg fun y => sq_nonneg _
    have hm : mass (S.bs (S.Y j)) ≤ 8 * Real.pi * S.g := W.massY_le
    have h2 : (γS / 4)⁻¹ * mass (S.bs (S.Y j)) ≤ 32 * Real.pi * S.g / γS := by
      rw [inv_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hγS]
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hV
    linarith
  have hM : 2 * ⟪mulSqrt S.midPiece (BandSrc.pM f), u⟫_ℝ ≤
      γM / 4 * ‖BandSrc.pM f‖ ^ 2 + 8 * ∫ y, S.midPiece y * (u : Plane → ℝ) y ^ 2 := by
    have h1 : 2 * ⟪mulSqrt S.midPiece (BandSrc.pM f), u⟫_ℝ ≤
        γM / 4 * ‖BandSrc.pM f‖ ^ 2 + (γM / 4)⁻¹ * ∫ y, S.midPiece y * (u : Plane → ℝ) y ^ 2 :=
      two_inner_sqrtMul_le' H.M_meas H.M_nonneg H.M_bdd (by positivity) _ _
    have hV : 0 ≤ ∫ y, S.midPiece y * (u : Plane → ℝ) y ^ 2 :=
      integral_nonneg fun y => mul_nonneg (H.M_nonneg y) (sq_nonneg _)
    have hinv : (γM / 4)⁻¹ ≤ 8 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      linarith
    have h3 := mul_le_mul_of_nonneg_right hinv hV
    linarith
  have hA' : ∑ i ∈ S.active, 2 * ⟪mulSqrt (S.bs (S.Y i)) (neut S κc x f i), u⟫_ℝ ≤
      γA / 4 * ∑ i ∈ S.active, ‖neut S κc x f i‖ ^ 2 + 32 * Real.pi * S.g / γA *
        ∑ j ∈ S.active, ∫ y, ((u : Plane → ℝ) y -
          ∫ y', (u : Plane → ℝ) y' ∂siteMeasure (S.bs (S.Y j))) ^ 2
            ∂siteMeasure (S.bs (S.Y j)) := by
    refine (Finset.sum_le_sum hA).trans (le_of_eq ?_)
    simp only [Finset.mul_sum, Finset.sum_add_distrib]
  have hS' : ∑ j ∈ S.slow, 2 * ⟪mulSqrt (S.bs (S.Y j)) (BandSrc.pW f j), u⟫_ℝ ≤
      γS / 4 * ∑ j ∈ S.slow, ‖BandSrc.pW f j‖ ^ 2 + 32 * Real.pi * S.g / γS *
        ∑ j ∈ S.slow, ∫ y, (u : Plane → ℝ) y ^ 2 ∂siteMeasure (S.bs (S.Y j)) := by
    refine (Finset.sum_le_sum hS).trans (le_of_eq ?_)
    simp only [Finset.mul_sum, Finset.sum_add_distrib]
  have hVs : 0 ≤ ∑ j ∈ S.active, ∫ y, ((u : Plane → ℝ) y -
      ∫ y', (u : Plane → ℝ) y' ∂siteMeasure (S.bs (S.Y j))) ^ 2 ∂siteMeasure (S.bs (S.Y j)) :=
    Finset.sum_nonneg fun j _ => integral_nonneg fun y => sq_nonneg _
  have hSs : 0 ≤ ∑ j ∈ S.slow, ∫ y, (u : Plane → ℝ) y ^ 2 ∂siteMeasure (S.bs (S.Y j)) :=
    Finset.sum_nonneg fun j _ => integral_nonneg fun y => sq_nonneg _
  have hMs : 0 ≤ ∫ y, S.midPiece y * (u : Plane → ℝ) y ^ 2 :=
    integral_nonneg fun y => mul_nonneg (H.M_nonneg y) (sq_nonneg _)
  have ha : 0 ≤ 32 * Real.pi * S.g / γA := by positivity
  have hb : 0 ≤ 32 * Real.pi * S.g / γS := by positivity
  rw [hsplit]
  nlinarith [mul_nonneg ha hSs, mul_nonneg ha hMs, mul_nonneg hb hVs, mul_nonneg hb hMs]

/-- The exterior couplings bounded through the residual estimate (res). -/
theorem nu_res_bound (H : GapHyp S κc ν β x γA γS γM εoff ηR) (hg : 0 < S.g) (hγA : 0 < γA)
    (hγS : 0 < γS) (hγM : 1 / 2 ≤ γM) (f : BandSrc ι) :
    2 * ⟪nuSrc S κc x f, S.resU x f⟫_ℝ ≤
      γA / 4 * ∑ i ∈ S.active, ‖neut S κc x f i‖ ^ 2 +
        γS / 4 * ∑ j ∈ S.slow, ‖BandSrc.pW f j‖ ^ 2 + γM / 4 * ‖BandSrc.pM f‖ ^ 2 +
        (32 * Real.pi * S.g / γA + 32 * Real.pi * S.g / γS + 8) *
          (ηR * ((∫ y, S.ext.θ y * (BandSrc.pR f : Plane → ℝ) y ^ 2) +
            (∫ y, S.ext.Z y * (S.resU x f : Plane → ℝ) y ^ 2) +
            Scales.τ S.g * S.resNormSq x f)) := by
  have hpi := Real.pi_pos
  have hCE : 0 ≤ 32 * Real.pi * S.g / γA + 32 * Real.pi * S.g / γS + 8 := by positivity
  exact (nu_res_le S H hg hγA hγS hγM f).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (H.res (BandSrc.pR f)) hCE))

/-- `α²‖u‖_k² = (1 + τ/10)‖u‖_k²`: either `α² = 1 + τ/10`, or `R = 0` and `‖u‖_k² = 0`. -/
theorem alpha_sq_resNormSq (H : GapHyp S κc ν β x γA γS γM εoff ηR) (f : BandSrc ι) :
    S.ext.α ^ 2 * S.resNormSq x f = (1 + Scales.τ S.g / 10) * S.resNormSq x f := by
  rcases H.α_sq with h | h
  · rw [h]
  · have hT : (fun y : Plane => Real.sqrt (S.resPiece y)) = fun _ => 0 := by
      funext y
      rw [h]
      simp
    have h0 : mulSqrt S.resPiece (BandSrc.pR f) = 0 := by
      show bddMulL2 (fun y => Real.sqrt (S.resPiece y)) (BandSrc.pR f) = 0
      rw [hT, Lp.eq_zero_iff_ae_eq_zero]
      filter_upwards [BandGaps.coeFn_bddMulL2 (T := fun _ : Plane => (0 : ℝ)) (b := 0)
        measurable_const (fun _ => by simp) (BandSrc.pR f)] with y hy
      rw [hy]
      simp
    have h1 : S.resNormSq x f = 0 := by
      rw [BandSites.resNormSq, h0, inner_zero_left]
    rw [h1, mul_zero, mul_zero]

end LTSmallExp.Comparison.BandGaps.Est