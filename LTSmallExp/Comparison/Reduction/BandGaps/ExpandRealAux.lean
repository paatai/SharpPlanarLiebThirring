import LTSmallExp.Comparison.Reduction.BandGaps.ExpandDefs

/-!
# The gaps of the band form: identities for the form at the active scalars

* `G_{k,q}` is linear (`fastResLin`): it is the Lax–Milgram solution operator of `respForm k q`
  applied to the functional `⟪φ, ·⟫`, and the solution depends linearly on the functional.
* The quadratic form `cᵀ M c` of a sum of matrices (`quad_assemble`) and of a diagonal matrix
  (`quad_diag`), and `⟪Σ c_k v_k, T Σ c_l v_l⟫ = Σ c_k c_l ⟪v_k, T v_l⟫`
  (`inner_sum_smul_map`).
* Under `GapHyp`: the entries of `M₀` at real `x` in the variables of the expansion
  (`M₀_re_eq`), the quadratic form of `M₀` at the active scalars (`toBilin_M₀_eq`), the field
  `U = G_k Φ` of the active scalars (`actU_eq`), and the exterior bracket of (realform) at `Φ f`
  (`bracket_eq`): the fields of the band data paired with `s_R` give
  `⟪s_R, (G_k − λ(G_k − G_{k,q}))Φ⟫`, `⟪s_R, G_k s_R⟫ = ‖u‖_k²`,
  `⟪(1 − θ) f_R, f_R⟫ = ‖f_R‖² − ∫ θ f_R²` and `⟪Z_κ u, u⟫ = ∫ Z_κ u²`.
* `⟪u + v, (G_k − G_{k,q})(u + v)⟫` expanded by the symmetry of `G_k` and `G_{k,q}`
  (`inner_add_sub_fastResR`).
-/

open MeasureTheory
open scoped InnerProductSpace

noncomputable section

namespace LTSmallExp.Comparison.BandGaps.ExpandReal

open LTFixedRank (L2 H1 toL2 complexL2)

/-! ### Linearity of `G_{k,q}` -/

/-- The Lax–Milgram solution is additive in the functional. -/
theorem formSolve_add (B : H1 →L[ℝ] H1 →L[ℝ] ℝ) (s t : H1 →L[ℝ] ℝ) :
    formSolve B (s + t) = formSolve B s + formSolve B t := by
  unfold formSolve
  split_ifs with h
  · rw [map_add, map_add]
  · rw [add_zero]

/-- The Lax–Milgram solution is homogeneous in the functional. -/
theorem formSolve_smul (B : H1 →L[ℝ] H1 →L[ℝ] ℝ) (c : ℝ) (s : H1 →L[ℝ] ℝ) :
    formSolve B (c • s) = c • formSolve B s := by
  unfold formSolve
  split_ifs with h
  · rw [LinearIsometryEquiv.map_smulₛₗ, starRingEnd_apply, star_trivial, map_smul]
  · rw [smul_zero]

theorem fastResR_add (k : ℝ) (q : Plane → ℝ) (φ ψ : L2) :
    FastRes.fastResR k q (φ + ψ) = FastRes.fastResR k q φ + FastRes.fastResR k q ψ := by
  rw [FastRes.fastResR, FastRes.fastResR, FastRes.fastResR, map_add,
    ContinuousLinearMap.add_comp, formSolve_add, map_add]

theorem fastResR_smul (k : ℝ) (q : Plane → ℝ) (c : ℝ) (φ : L2) :
    FastRes.fastResR k q (c • φ) = c • FastRes.fastResR k q φ := by
  rw [FastRes.fastResR, FastRes.fastResR, map_smulₛₗ, starRingEnd_apply, star_trivial,
    ContinuousLinearMap.smul_comp, formSolve_smul, map_smul]

/-- `G_{k,q}` as a linear map. -/
def fastResLin (k : ℝ) (q : Plane → ℝ) : L2 →ₗ[ℝ] L2 where
  toFun := FastRes.fastResR k q
  map_add' := fastResR_add k q
  map_smul' := fastResR_smul k q

theorem fastResLin_apply (k : ℝ) (q : Plane → ℝ) (φ : L2) :
    fastResLin k q φ = FastRes.fastResR k q φ := rfl

theorem resolventL_eq (x : ℝ) (v : L2) :
    resolventL x v = LTFixedRank.resolvent 0 (Real.exp x) v := rfl

/-- `⟪u + v, (G_k − G_{k,q})(u + v)⟫` expanded by the symmetry of `G_k` and `G_{k,q}`. -/
theorem inner_add_sub_fastResR {q : Plane → ℝ} (hqm : Measurable q) (hq0 : ∀ y, 0 ≤ q y)
    (hqb : ∃ B, ∀ y, q y ≤ B) {k : ℝ} (hk : 0 < k) (u v : L2) :
    ⟪u + v, LTFixedRank.resolvent 0 k (u + v)⟫_ℝ - ⟪u + v, FastRes.fastResR k q (u + v)⟫_ℝ =
      ⟪u, LTFixedRank.resolvent 0 k u⟫_ℝ - ⟪u, FastRes.fastResR k q u⟫_ℝ +
        2 * (⟪v, LTFixedRank.resolvent 0 k u⟫_ℝ - ⟪v, FastRes.fastResR k q u⟫_ℝ) +
        (⟪v, LTFixedRank.resolvent 0 k v⟫_ℝ - ⟪v, FastRes.fastResR k q v⟫_ℝ) := by
  have hG : ⟪u, LTFixedRank.resolvent 0 k v⟫_ℝ = ⟪v, LTFixedRank.resolvent 0 k u⟫_ℝ := by
    rw [← inner_resolvent_comm hk, real_inner_comm]
  rw [inner_resolvent_add_self hk, fastResR_add, inner_add_left, inner_add_right,
    inner_add_right, hG, FastRes.inner_fastResR_comm hqm hq0 hqb hk u v]
  ring

/-! ### Quadratic forms -/

/-- The quadratic form of a combination of seven matrices. -/
theorem quad_assemble {n : ℕ} {c : Fin n → ℝ} {M A₁ A₂ A₃ A₄ A₅ A₆ A₇ : Fin n → Fin n → ℝ}
    {r₃ r₄ r₅ r₆ r₇ X₁ X₂ X₃ X₄ X₅ X₆ X₇ : ℝ}
    (hM : ∀ k l, M k l = A₁ k l + A₂ k l - r₃ * A₃ k l + r₄ * A₄ k l + r₅ * A₅ k l +
      r₆ * A₆ k l + r₇ * A₇ k l)
    (h₁ : ∑ k, ∑ l, c k * A₁ k l * c l = X₁) (h₂ : ∑ k, ∑ l, c k * A₂ k l * c l = X₂)
    (h₃ : ∑ k, ∑ l, c k * A₃ k l * c l = X₃) (h₄ : ∑ k, ∑ l, c k * A₄ k l * c l = X₄)
    (h₅ : ∑ k, ∑ l, c k * A₅ k l * c l = X₅) (h₆ : ∑ k, ∑ l, c k * A₆ k l * c l = X₆)
    (h₇ : ∑ k, ∑ l, c k * A₇ k l * c l = X₇) :
    ∑ k, ∑ l, c k * M k l * c l = X₁ + X₂ - r₃ * X₃ + r₄ * X₄ + r₅ * X₅ + r₆ * X₆ + r₇ * X₇ := by
  subst h₁ h₂ h₃ h₄ h₅ h₆ h₇
  simp only [hM, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- The quadratic form of a diagonal matrix. -/
theorem quad_diag {n : ℕ} (c d : Fin n → ℝ) :
    ∑ k, ∑ l, c k * (if k = l then d k else 0) * c l = ∑ k, c k ^ 2 * d k := by
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

/-- `⟪Σ c_k v_k, T Σ c_l v_l⟫ = Σ c_k ⟪v_k, T v_l⟫ c_l`. -/
theorem inner_sum_smul_map {n : ℕ} (T : L2 →ₗ[ℝ] L2) (c : Fin n → ℝ) (v : Fin n → L2) :
    ⟪∑ k, c k • v k, T (∑ l, c l • v l)⟫_ℝ = ∑ k, ∑ l, c k * ⟪v k, T (v l)⟫_ℝ * c l := by
  rw [map_sum, sum_inner]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [_root_.inner_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, real_inner_smul_left, real_inner_smul_right]
  ring

theorem bracket_alg {A B C E A₁ A₂ lam α R N Θ Z : ℝ} (hA : A = A₁ - lam * (A₁ - A₂))
    (hB : B = R) (hC : C = N - Θ) (hE : E = Z) :
    2 * A + α ^ 2 * B - C + E = 2 * A₁ - 2 * lam * (A₁ - A₂) + α ^ 2 * R - N + Θ + Z := by
  subst hA hB hC hE
  ring

variable {ι : Type*} [Fintype ι] (S : BandSites ι) {κc : BandConsts} {x : ℝ}

omit [Fintype ι] in
/-- A sum over the enumerated active sites is the sum over the active sites. -/
theorem sum_site (F : ι → ℝ) : ∑ k, F (S.site k) = ∑ i ∈ S.active, F i :=
  (Equiv.sum_comp S.enum (fun i : ↥S.active => F i.1)).trans (Finset.sum_coe_sort S.active F)

omit [Fintype ι] in
/-- `cᵀ(⟪φ_k, T φ_l⟫)c = ⟪Φ, T Φ⟫`. -/
theorem inner_phiSrc_map (T : L2 →ₗ[ℝ] L2) (f : BandSrc ι) :
    ⟪phiSrc S κc x f, T (phiSrc S κc x f)⟫_ℝ =
      ∑ k, ∑ l, S.Φc κc x f k * ⟪phiK S κc x k, T (phiK S κc x l)⟫_ℝ * S.Φc κc x f l :=
  inner_sum_smul_map T _ _

omit [Fintype ι] in
theorem inner_phiSrc_fastResR (f : BandSrc ι) :
    ⟪phiSrc S κc x f, FastRes.fastResR (Real.exp x) S.qb (phiSrc S κc x f)⟫_ℝ =
      ∑ k, ∑ l, S.Φc κc x f k * ⟪phiK S κc x k,
        FastRes.fastResR (Real.exp x) S.qb (phiK S κc x l)⟫_ℝ * S.Φc κc x f l :=
  inner_sum_smul_map (fastResLin (Real.exp x) S.qb) _ _

/-! ### The band data under `GapHyp` -/

section Hyp

variable {ν β γA γS γM εoff ηR : ℝ} (H : GapHyp S κc ν β x γA γS γM εoff ηR)
include H

theorem weightOK : WeightOK S.qb := ⟨H.q_meas, H.q_nonneg, H.q_bdd⟩

theorem wellOK_active : ∀ j ∈ S.active, WellOK (S.bs (S.Y j)) := fun j hj =>
  ⟨(H.wellA j hj).meas, (H.wellA j hj).nonneg, (H.wellA j hj).bddY, (H.wellA j hj).integrableY,
    (H.wellA j hj).massY_pos⟩

theorem wellOK_slow : ∀ j ∈ S.slow, WellOK (S.bs (S.Y j)) := fun j hj =>
  ⟨(H.wellS j hj).meas, (H.wellS j hj).nonneg, (H.wellS j hj).bddY, (H.wellS j hj).integrableY,
    (H.wellS j hj).massY_pos⟩

/-- The active source of `i_k` is `φ_k`. -/
theorem actSrc_site (k : Fin S.nAct) :
    S.actSrc κc (S.site k) x = complexL2 (phiK S κc x k) :=
  actSrc_eq S H.vec (H.wellA _ (S.enum k).2) (H.near _ (S.enum k).2)

/-- The active field of `i_k` is `u_k`. -/
theorem actField_site (k : Fin S.nAct) :
    S.actField κc (S.site k) x = complexL2 (uK S κc x k) :=
  actField_eq S H.vec (H.wellA _ (S.enum k).2) (H.near _ (S.enum k).2)

theorem reL2_actField_site (k : Fin S.nAct) :
    reL2 (S.actField κc (S.site k) x) = uK S κc x k :=
  reL2_actField S H.vec (H.wellA _ (S.enum k).2) (H.near _ (S.enum k).2)

/-- The field of the active scalars is `U = G_k Φ`. -/
theorem actU_eq (f : BandSrc ι) : S.actU κc x f = resolventL x (phiSrc S κc x f) := by
  rw [BandSites.actU, phiSrc, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, reL2_actField_site S H k]
  rfl

/-- The entries of `M₀` at real `x` in the variables of the expansion. -/
theorem M₀_re_eq (lam CJ cJ : ℝ) (k l : Fin S.nAct) :
    ((S.bandData lam { κc with CJ := CJ, cJ := cJ }).M₀ x).map Complex.re k l =
      (if k = l then Real.log (S.pl (S.site k) / S.κ) - x else 0) + (S.Qm κc x k l).re -
        2 * Real.pi * (lam * (⟪phiK S κc x k, resolventL x (phiK S κc x l)⟫_ℝ -
          ⟪phiK S κc x k, FastRes.fastResR (Real.exp x) S.qb (phiK S κc x l)⟫_ℝ)) +
        CJ * Real.exp (-(cJ * Scales.K S.g)) * (S.UtU κc x k l).re +
        CJ * (∑ j ∈ S.active, ⟪nColR S j (S.site k) (uK S κc x k),
          nColR S j (S.site l) (uK S κc x l)⟫_ℝ) +
        CJ / Scales.d₀' S.g * (∑ j ∈ S.slow, ⟪pColR S j (uK S κc x k),
          pColR S j (uK S κc x l)⟫_ℝ) +
        κc.CI * (if k = l then S.innerW (S.site k) else 0) := by
  have hφ : ∀ k, S.actSrc { κc with CJ := CJ, cJ := cJ } (S.site k) x =
      complexL2 (phiK S κc x k) := actSrc_site (κc := κc) S H
  have hu : ∀ k, S.actField { κc with CJ := CJ, cJ := cJ } (S.site k) x =
      complexL2 (uK S κc x k) := actField_site (κc := κc) S H
  rw [M₀_re, Fm_re S (weightOK S H) lam hφ, NtN_re S (wellOK_active S H) hu,
    PtP_re S (wellOK_slow S H) hu]
  rfl

/-- The quadratic form of `M₀` at the active scalars. -/
theorem toBilin_M₀_eq (lam CJ cJ : ℝ) (f : BandSrc ι) :
    Matrix.toBilin' (((S.bandData lam { κc with CJ := CJ, cJ := cJ }).M₀ x).map Complex.re)
        (S.Φc κc x f) (S.Φc κc x f) =
      diagQ S κc x f + offQ S κc x f -
        2 * Real.pi * (lam * (⟪phiSrc S κc x f, resolventL x (phiSrc S κc x f)⟫_ℝ -
          ⟪phiSrc S κc x f, FastRes.fastResR (Real.exp x) S.qb (phiSrc S κc x f)⟫_ℝ)) +
        CJ * Real.exp (-(cJ * Scales.K S.g)) * S.uGram κc x f +
        CJ * ∑ j ∈ S.active, ‖nVec S κc x f j‖ ^ 2 +
        CJ / Scales.d₀' S.g * ∑ j ∈ S.slow, ‖pVec S κc x f j‖ ^ 2 +
        κc.CI * ∑ i ∈ S.active, S.innerW i * S.actCoef κc x i f ^ 2 := by
  have h₂ : ∑ k, ∑ l, S.Φc κc x f k * (S.Qm κc x k l).re * S.Φc κc x f l = offQ S κc x f :=
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have h₃ : ∑ k, ∑ l, S.Φc κc x f k * (lam * (⟪phiK S κc x k, resolventL x (phiK S κc x l)⟫_ℝ -
      ⟪phiK S κc x k, FastRes.fastResR (Real.exp x) S.qb (phiK S κc x l)⟫_ℝ)) * S.Φc κc x f l =
      lam * (⟪phiSrc S κc x f, resolventL x (phiSrc S κc x f)⟫_ℝ -
        ⟪phiSrc S κc x f, FastRes.fastResR (Real.exp x) S.qb (phiSrc S κc x f)⟫_ℝ) := by
    rw [inner_phiSrc_map S (resolventL x), inner_phiSrc_fastResR, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  have h₄ : ∑ k, ∑ l, S.Φc κc x f k * (S.UtU κc x k l).re * S.Φc κc x f l = S.uGram κc x f :=
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have h₇ : ∑ k, S.Φc κc x f k ^ 2 * S.innerW (S.site k) =
      ∑ i ∈ S.active, S.innerW i * S.actCoef κc x i f ^ 2 := by
    rw [← sum_site S fun i => S.innerW i * S.actCoef κc x i f ^ 2]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [Matrix.toBilin'_apply]
  exact quad_assemble (M₀_re_eq S H lam CJ cJ) (quad_diag _ _) h₂ h₃ h₄ (quad_sum_inner _ _ _)
    (quad_sum_inner _ _ _) ((quad_diag _ _).trans h₇)

/-- The fields of the band data paired with the residual source. -/
theorem inner_sR_field (lam CJ cJ : ℝ) (f : BandSrc ι) :
    ⟪bddMulL2 (fun y => Real.sqrt ((S.bandData lam { κc with CJ := CJ, cJ := cJ }).R y))
        (S.Φ κc x f).2,
      ∑ i ∈ Finset.univ, (S.Φ κc x f).1 i •
        reL2 ((S.bandData lam { κc with CJ := CJ, cJ := cJ }).field i x)⟫_ℝ =
      ⟪mulSqrt S.resPiece (BandSrc.pR f), resolventL x (phiSrc S κc x f)⟫_ℝ -
        lam * (⟪mulSqrt S.resPiece (BandSrc.pR f), resolventL x (phiSrc S κc x f)⟫_ℝ -
          ⟪mulSqrt S.resPiece (BandSrc.pR f),
            FastRes.fastResR (Real.exp x) S.qb (phiSrc S κc x f)⟫_ℝ) := by
  have hφ : ∀ k, S.actSrc { κc with CJ := CJ, cJ := cJ } (S.site k) x =
      complexL2 (phiK S κc x k) := actSrc_site (κc := κc) S H
  have hU : ∑ i, S.Φc κc x f i •
      reL2 ((S.bandData lam { κc with CJ := CJ, cJ := cJ }).field i x) =
      resolventL x (phiSrc S κc x f) - lam • (resolventL x (phiSrc S κc x f) -
        FastRes.fastResR (Real.exp x) S.qb (phiSrc S κc x f)) := by
    simp only [reL2_field S (weightOK S H) lam hφ, resolventL_eq, ← fastResLin_apply, phiSrc,
      map_sum, map_smul]
    rw [← Finset.sum_sub_distrib, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    module
  have hR : (S.bandData lam { κc with CJ := CJ, cJ := cJ }).R = S.resPiece := H.R_eq
  have hs : bddMulL2 (fun y => Real.sqrt (S.resPiece y)) (BandSrc.pR f) =
      mulSqrt S.resPiece (BandSrc.pR f) := rfl
  have hΦ1 : (S.Φ κc x f).1 = S.Φc κc x f := rfl
  have hΦ2 : (S.Φ κc x f).2 = BandSrc.pR f := rfl
  rw [hΦ1, hΦ2, hU, hR, hs, inner_sub_right, real_inner_smul_right, inner_sub_right]

/-- The residual energy `‖u‖_k² = ⟪s_R, u⟫` in the variables of the band data. -/
theorem inner_sR_resolvent (lam CJ cJ : ℝ) (f : BandSrc ι) :
    ⟪bddMulL2 (fun y => Real.sqrt ((S.bandData lam { κc with CJ := CJ, cJ := cJ }).R y))
        (S.Φ κc x f).2,
      LTFixedRank.resolvent 0 (Real.exp x)
        (bddMulL2 (fun y => Real.sqrt ((S.bandData lam { κc with CJ := CJ, cJ := cJ }).R y))
          (S.Φ κc x f).2)⟫_ℝ = S.resNormSq x f := by
  have hR : (S.bandData lam { κc with CJ := CJ, cJ := cJ }).R = S.resPiece := H.R_eq
  rw [hR]
  rfl

/-- `⟪(1 − θ) f_R, f_R⟫ = ‖f_R‖² − ∫ θ f_R²`. -/
theorem inner_one_sub_θ (lam CJ cJ : ℝ) (f : BandSrc ι) :
    ⟪bddMulL2 (fun y => 1 - (S.bandData lam { κc with CJ := CJ, cJ := cJ }).θ y)
        (S.Φ κc x f).2, (S.Φ κc x f).2⟫_ℝ =
      ‖BandSrc.pR f‖ ^ 2 - ∫ y, S.ext.θ y * (BandSrc.pR f : Plane → ℝ) y ^ 2 := by
  obtain ⟨B, hB⟩ := H.θ_bdd
  have hb : ∀ y, |S.ext.θ y| ≤ B := fun y => by rw [abs_of_nonneg (H.θ_nonneg y)]; exact hB y
  have hθ : (S.bandData lam { κc with CJ := CJ, cJ := cJ }).θ = S.ext.θ := rfl
  have hΦ2 : (S.Φ κc x f).2 = BandSrc.pR f := rfl
  rw [hθ, hΦ2, bddMulL2_one_sub H.θ_meas hb, inner_sub_left, real_inner_self_eq_norm_sq,
    inner_bddMulL2_left H.θ_meas hb]
  congr 2
  funext y
  ring

/-- `⟪Z_κ u, u⟫ = ∫ Z_κ u²` in the variables of the band data. -/
theorem inner_Z_resolvent (lam CJ cJ : ℝ) (f : BandSrc ι) :
    ⟪bddMulL2 (S.bandData lam { κc with CJ := CJ, cJ := cJ }).Z
        (LTFixedRank.resolvent 0 (Real.exp x)
          (bddMulL2 (fun y => Real.sqrt ((S.bandData lam { κc with CJ := CJ, cJ := cJ }).R y))
            (S.Φ κc x f).2)),
      LTFixedRank.resolvent 0 (Real.exp x)
        (bddMulL2 (fun y => Real.sqrt ((S.bandData lam { κc with CJ := CJ, cJ := cJ }).R y))
          (S.Φ κc x f).2)⟫_ℝ =
      ∫ y, S.ext.Z y * (S.resU x f : Plane → ℝ) y ^ 2 := by
  obtain ⟨B, hB⟩ := H.Z_bdd
  have hb : ∀ y, |S.ext.Z y| ≤ B := fun y => by rw [abs_of_nonneg (H.Z_nonneg y)]; exact hB y
  have hR : (S.bandData lam { κc with CJ := CJ, cJ := cJ }).R = S.resPiece := H.R_eq
  have hZ : (S.bandData lam { κc with CJ := CJ, cJ := cJ }).Z = S.ext.Z := rfl
  have hu : LTFixedRank.resolvent 0 (Real.exp x)
      (bddMulL2 (fun y => Real.sqrt (S.resPiece y)) (S.Φ κc x f).2) = S.resU x f := rfl
  rw [hR, hZ, hu, inner_bddMulL2_left H.Z_meas hb]
  congr 1
  funext y
  ring

/-- The exterior bracket of (realform) at `Φ f`. -/
theorem bracket_eq (lam CJ cJ : ℝ) (f : BandSrc ι) :
    2 * ⟪bddMulL2 (fun y => Real.sqrt ((S.bandData lam { κc with CJ := CJ, cJ := cJ }).R y))
        (S.Φ κc x f).2,
      ∑ i ∈ Finset.univ, (S.Φ κc x f).1 i •
        reL2 ((S.bandData lam { κc with CJ := CJ, cJ := cJ }).field i x)⟫_ℝ +
      (S.bandData lam { κc with CJ := CJ, cJ := cJ }).α ^ 2 *
        ⟪bddMulL2 (fun y => Real.sqrt ((S.bandData lam { κc with CJ := CJ, cJ := cJ }).R y))
          (S.Φ κc x f).2,
        LTFixedRank.resolvent 0 (Real.exp x)
          (bddMulL2 (fun y => Real.sqrt ((S.bandData lam { κc with CJ := CJ, cJ := cJ }).R y))
            (S.Φ κc x f).2)⟫_ℝ -
      ⟪bddMulL2 (fun y => 1 - (S.bandData lam { κc with CJ := CJ, cJ := cJ }).θ y)
        (S.Φ κc x f).2, (S.Φ κc x f).2⟫_ℝ +
      ⟪bddMulL2 (S.bandData lam { κc with CJ := CJ, cJ := cJ }).Z
          (LTFixedRank.resolvent 0 (Real.exp x)
            (bddMulL2 (fun y => Real.sqrt ((S.bandData lam { κc with CJ := CJ, cJ := cJ }).R y))
              (S.Φ κc x f).2)),
        LTFixedRank.resolvent 0 (Real.exp x)
          (bddMulL2 (fun y => Real.sqrt ((S.bandData lam { κc with CJ := CJ, cJ := cJ }).R y))
            (S.Φ κc x f).2)⟫_ℝ =
      2 * ⟪mulSqrt S.resPiece (BandSrc.pR f), resolventL x (phiSrc S κc x f)⟫_ℝ -
        2 * lam * (⟪mulSqrt S.resPiece (BandSrc.pR f), resolventL x (phiSrc S κc x f)⟫_ℝ -
          ⟪mulSqrt S.resPiece (BandSrc.pR f),
            FastRes.fastResR (Real.exp x) S.qb (phiSrc S κc x f)⟫_ℝ) +
        S.ext.α ^ 2 * S.resNormSq x f - ‖BandSrc.pR f‖ ^ 2 +
        (∫ y, S.ext.θ y * (BandSrc.pR f : Plane → ℝ) y ^ 2) +
        ∫ y, S.ext.Z y * (S.resU x f : Plane → ℝ) y ^ 2 :=
  bracket_alg (inner_sR_field S H lam CJ cJ f) (inner_sR_resolvent S H lam CJ cJ f)
    (inner_one_sub_θ S H lam CJ cJ f) (inner_Z_resolvent S H lam CJ cJ f)

end Hyp

end LTSmallExp.Comparison.BandGaps.ExpandReal
