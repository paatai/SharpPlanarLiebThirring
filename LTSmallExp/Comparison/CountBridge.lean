import LTFixedRank.Spectral.BSBackground
import LTSmallExp.Comparison.Inertia

/-!
# The count `N_V(u)` as an index of forms on `H¹`

The count `N_V(u) = negCount V u` (paper, lines 172–174: the strict count of the momenta
`k_j(V) > u`) is the largest dimension of a space of test functions on which
`q_V(f) + u² ‖f‖² < 0`. The comparison of §9 works with forms on `H¹` (paper, lines 1531–1575,
the form (realform); lines 1632–1657, the embedding and (sch)), and with the field block of the
completion of the square in `v` (lines 1640–1641). This file identifies the two descriptions.

* `countForm V u`, the form `(f, g) ↦ ∫ V f g − ⟪∇f, ∇g⟫ − u² ⟪f, g⟫` on `H¹`; on test
  functions `countForm V u (f, f) = −(q_V(f) + u² ‖f‖²)` (`countForm_ofTest`).
* (CB1) `negCount_le_formIndex_countForm`: `N_V(u) ≤ n_+(countForm V u)` for form-bounded `V`
  (test functions embed into `H¹`).
* (CB2) `formIndex_countForm_le_negCount`: `n_+(countForm X u) ≤ N_X(u)` for every `X`:
  a finite-dimensional subspace of `H¹` on which the bounded form is positive definite is
  approximated by test functions (`exists_test_subspace_pos`; positivity on the unit sphere of a
  finite-dimensional space is open). Hence `negCount_eq_formIndex_countForm`.
* (CB3) The field block `fieldOp X u = 1 − bsAdd X u` on `H1u u` (`H¹` with `⟪·, ·⟫_u`) is
  symmetric with `⟪A v, v⟫_u = ⟪v, v⟫_u − ∫ X v²` (`inner_fieldOp`), and
  `n_−(A) = n_+(countForm X u) ≤ N_X(u)`, with equality for form-bounded `X`
  (`negIndex_fieldOp_le_negCount`, `negIndex_fieldOp_eq_negCount`).
* (CB4) `isUnit_fieldOp`: `A` is invertible when `−u²` is not an eigenvalue (`NoEigenAt X u`),
  under the hypotheses of `resolvent_spec`. `NoEigenAt X u` fails for at most countably many
  `u > 0`, for every `X` (`countable_not_noEigenAt`), hence for a.e. `u` and, at the momenta
  `u = κ e^x` of (sch), for a.e. real `x` (`ae_noEigenAt`, `ae_noEigenAt_mul_exp`).
* `formIndex_Ici_block_fieldOp_eq`, `formIndex_Ioi_block_fieldOp_eq`: the Haynsworth splitting
  with the field block, `n_≥(B) = N_X(u) + n_≥(M + ⟪A⁻¹S·, S·⟫_u)`, the form behind (sch).
-/

open MeasureTheory Module Set LTFixedRank
open scoped RealInnerProductSpace Pointwise

noncomputable section

namespace LTSmallExp.Comparison

/-! ### The form of the count on `H¹` -/

/-- The form `(f, g) ↦ ∫ V f g − ⟪∇f, ∇g⟫ − u² ⟪f, g⟫` on `H¹`, whose positive directions are
counted by `N_V(u)` (`negCount_eq_formIndex_countForm`). -/
def countForm (V : Plane → ℝ) (u : ℝ) : LinearMap.BilinForm ℝ H1 :=
  ContinuousLinearMap.toLinearMap₁₂ (formV V - innerU u)

theorem countForm_apply (V : Plane → ℝ) (u : ℝ) (f g : H1) :
    countForm V u f g = formV V f g - ⟪grad f, grad g⟫ - u ^ 2 * ⟪toL2 f, toL2 g⟫ := by
  show (formV V - innerU u) f g = _
  rw [sub_apply, sub_apply, innerU_apply]
  ring

theorem countForm_self (V : Plane → ℝ) (u : ℝ) (f : H1) :
    countForm V u f f = -(energyH1 V f + u ^ 2 * ‖toL2 f‖ ^ 2) := by
  rw [countForm_apply, energyH1, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring

theorem countForm_isSymm (V : Plane → ℝ) (u : ℝ) : (countForm V u).IsSymm := by
  refine LinearMap.BilinForm.isSymm_def.2 fun f g => ?_
  rw [countForm_apply, countForm_apply, formV_comm V f g, real_inner_comm (grad f) (grad g),
    real_inner_comm (toL2 f) (toL2 g)]

/-- On test functions, `countForm V u (f, f) = −(q_V(f) + u² ‖f‖²)`. -/
theorem countForm_ofTest {V : Plane → ℝ} (hV : FormBounded V) (u : ℝ) (φ : testFunctions) :
    countForm V u (ofTest φ) (ofTest φ) = -(energy V φ + u ^ 2 * massSq φ) := by
  rw [countForm_self, energyH1, ResolventGap.formV_ofTest hV, norm_grad_ofTest_sq,
    norm_toL2_ofTest_sq]
  rfl

/-! ### (CB1): test functions embed into `H¹` -/

/-- **(CB1)** `N_V(u) ≤ n_+(countForm V u)` (paper, (sch), line 1654: the count `N_V(κe^x)` on
the left is bounded through forms on `H¹`, lines 1531–1575). A space of test functions on which
`q_V + u² ‖·‖² < 0` embeds into `H¹` as a space on which `countForm V u` is positive. -/
theorem negCount_le_formIndex_countForm {V : Plane → ℝ} (hV : FormBounded V) (u : ℝ) :
    negCount V u ≤ formIndex (Ioi 0) (countForm V u) := by
  unfold negCount
  refine iSup_le fun F => iSup_le fun hF => iSup_le fun _ => iSup_le fun hneg => ?_
  set T : F →ₗ[ℝ] H1 := ofTest ∘ₗ Submodule.inclusion hF
  have hT : Function.Injective T := ofTest_injective.comp (Submodule.inclusion_injective hF)
  rw [← LinearMap.finrank_range_of_inj hT]
  refine le_formIndex _ ?_
  rintro _ ⟨f, rfl⟩ hf0
  have hf : (f : Plane → ℝ) ≠ 0 := fun h => hf0 (by
    rw [show f = 0 from Subtype.ext h, map_zero])
  have e : T f = ofTest ⟨f, hF f.2⟩ := rfl
  rw [e, mem_Ioi, countForm_ofTest hV]
  exact neg_pos.2 (hneg f f.2 hf)

/-! ### (CB2): approximation by test functions -/

/-- A finite-dimensional subspace of `H¹` on which a bounded form is positive definite is
approximated by a space of test functions of the same dimension on which the form is still
positive definite: positivity on the unit sphere of a finite-dimensional space is open. -/
theorem exists_test_subspace_pos (B : H1 →L[ℝ] H1 →L[ℝ] ℝ) (W : Submodule ℝ H1)
    [FiniteDimensional ℝ W] (hW : ∀ v ∈ W, v ≠ 0 → 0 < B v v) :
    ∃ W' : Submodule ℝ H1, FiniteDimensional ℝ W' ∧ W' ≤ LinearMap.range ofTest ∧
      finrank ℝ W' = finrank ℝ W ∧ ∀ v ∈ W', v ≠ 0 → 0 < B v v := by
  obtain ⟨δ, hδ, hgap⟩ := exists_gap W (φ := fun v => -B v v)
    (B.continuous₂.comp (continuous_id.prodMk continuous_id)).neg
    (fun c x => by simp only [map_smul, smul_apply, smul_eq_mul]; ring)
    (fun x hx hx0 => neg_neg_of_pos (hW x hx hx0))
  set ε : ℝ := min 1 (δ / (2 * (3 * ‖B‖ + 1))) with hε
  have hε0 : 0 < ε := lt_min one_pos (div_pos hδ (by positivity))
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεB : 3 * ‖B‖ * ε ≤ δ / 2 := by
    have h1 : ε ≤ δ / (2 * (3 * ‖B‖ + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [norm_nonneg B]
  obtain ⟨T, hTr, hT⟩ := exists_approx W hε0
  have hpos : ∀ w : W, w ≠ 0 → 0 < B (T w) (T w) := by
    intro w hw0
    have hw0' : (w : H1) ≠ 0 := fun h => hw0 (Subtype.ext h)
    have hn : 0 < ‖(w : H1)‖ := norm_pos_iff.2 hw0'
    have h1 : δ * ‖(w : H1)‖ ^ 2 ≤ B w w := by
      have := hgap w w.2
      linarith
    have hTw : ‖T w‖ + ‖(w : H1)‖ ≤ 3 * ‖(w : H1)‖ := by
      have h2 := norm_le_insert' (T w) (w : H1)
      nlinarith [hT w, norm_nonneg (w : H1)]
    have hd : |B (T w) (T w) - B w w| ≤ 3 * ‖B‖ * ε * ‖(w : H1)‖ ^ 2 := by
      refine (quad_sub_le B w (T w)).trans ?_
      calc ‖B‖ * ‖T w - w‖ * (‖T w‖ + ‖(w : H1)‖)
          ≤ ‖B‖ * (ε * ‖(w : H1)‖) * (3 * ‖(w : H1)‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hT w) (norm_nonneg B)) hTw
              (by positivity) (by positivity)
        _ = 3 * ‖B‖ * ε * ‖(w : H1)‖ ^ 2 := by ring
    have h3 := neg_abs_le (B (T w) (T w) - B w w)
    have h4 : 3 * ‖B‖ * ε * ‖(w : H1)‖ ^ 2 ≤ δ / 2 * ‖(w : H1)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hεB (sq_nonneg _)
    have h5 : 0 < δ * ‖(w : H1)‖ ^ 2 := by positivity
    linarith
  have hTinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    by_contra h0
    have := hpos w h0
    simp [hw] at this
  refine ⟨LinearMap.range T, inferInstance, ?_, LinearMap.finrank_range_of_inj hTinj, ?_⟩
  · rintro _ ⟨w, rfl⟩
    exact hTr w
  · rintro _ ⟨w, rfl⟩ h0
    exact hpos w fun h => h0 (by rw [h, map_zero])

/-- A space of test functions, seen in `H¹`, on which `countForm X u` is positive definite has
dimension at most `N_X(u)`. -/
theorem le_negCount_of_le_range {X : Plane → ℝ} (hX : FormBounded X) (u : ℝ)
    {W : Submodule ℝ H1} [FiniteDimensional ℝ W] (hWr : W ≤ LinearMap.range ofTest)
    (hW : ∀ v ∈ W, v ≠ 0 → 0 < countForm X u v v) :
    (finrank ℝ W : ℕ∞) ≤ negCount X u := by
  set G₀ := W.comap ofTest
  have hmap : G₀.map ofTest = W := Submodule.map_comap_eq_of_le hWr
  let e : G₀ ≃ₗ[ℝ] W := (Submodule.equivMapOfInjective ofTest ofTest_injective G₀).trans
    (LinearEquiv.ofEq _ _ hmap)
  have : FiniteDimensional ℝ G₀ := e.symm.finiteDimensional
  set Ft := G₀.map testFunctions.subtype
  have hFt : Ft ≤ testFunctions := by
    rintro _ ⟨φ, _, rfl⟩
    exact φ.2
  have hrank : finrank ℝ Ft = finrank ℝ W := by
    rw [finrank_map_subtype, ← finrank_map_ofTest, hmap]
  have hneg : ∀ f ∈ Ft, f ≠ 0 → energy X f + u ^ 2 * massSq f < 0 := by
    rintro _ ⟨φ, hφ, rfl⟩ hf0
    have hφ0 : φ ≠ 0 := by
      rintro rfl
      exact hf0 rfl
    have h1 := hW (ofTest φ) hφ fun h => hφ0 (ofTest_injective (h.trans (map_zero ofTest).symm))
    rw [countForm_ofTest hX] at h1
    exact neg_pos.1 h1
  rw [← hrank]
  unfold negCount
  exact le_iSup_of_le Ft (le_iSup_of_le hFt (le_iSup_of_le inferInstance
    (le_iSup_of_le hneg le_rfl)))

/-- **(CB2)** `n_+(countForm X u) ≤ N_X(u)` for every `X` (paper, lines 1635–1641 and 1657:
the field block is counted by the exterior count). For form-bounded `X`, a finite-dimensional
subspace of `H¹` on which the form is positive definite is approximated by test functions
(`exists_test_subspace_pos`); otherwise `∫ X f g` is replaced by `0` and the form is negative. -/
theorem formIndex_countForm_le_negCount (X : Plane → ℝ) (u : ℝ) :
    formIndex (Ioi 0) (countForm X u) ≤ negCount X u := by
  by_cases hX : FormBounded X
  · refine formIndex_le fun W _ hW => ?_
    obtain ⟨W', hW'd, hW'r, hW'n, hW'⟩ :=
      exists_test_subspace_pos (formV X - innerU u) W fun v hv hv0 => hW v hv hv0
    rw [← hW'n]
    exact le_negCount_of_le_range hX u hW'r hW'
  · refine formIndex_le fun W _ hW => ?_
    have hbot : W = ⊥ := by
      refine (Submodule.eq_bot_iff W).2 fun v hv => ?_
      by_contra hv0
      have h1 := hW v hv hv0
      have h0 : formV X = 0 := by simp [formV, hX]
      rw [mem_Ioi, countForm_apply, h0, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq] at h1
      simp only [zero_apply, zero_sub] at h1
      nlinarith [sq_nonneg ‖grad v‖, mul_nonneg (sq_nonneg u) (sq_nonneg ‖toL2 v‖)]
    subst hbot
    simp

/-- `N_V(u) = n_+(countForm V u)` for form-bounded `V`. -/
theorem negCount_eq_formIndex_countForm {V : Plane → ℝ} (hV : FormBounded V) (u : ℝ) :
    negCount V u = formIndex (Ioi 0) (countForm V u) :=
  le_antisymm (negCount_le_formIndex_countForm hV u) (formIndex_countForm_le_negCount V u)

/-! ### (CB3): the field block -/

/-- **The field block** (paper, line 1635 and lines 1640–1641): `A = 1 − bsAdd X u` on `H1u u`,
the space `H¹` with the inner product `⟪·, ·⟫_u`, so that `⟪A v, w⟫_u = ⟪v, w⟫_u − ∫ X v w`
(`inner_fieldOp`). In `c^*Mc + 2π[−‖v − wc‖_k² + ∫ X_κ |v|²]` the block in `v`, in which the
square is completed, is `−2π ⟪A v, v⟫_k` for `X = X_κ` and `u = k`. -/
def fieldOp (X : Plane → ℝ) (u : ℝ) : H1u u →L[ℝ] H1u u := 1 - bsAdd X u

theorem inner_fieldOp (X : Plane → ℝ) {u : ℝ} (hu : u ≠ 0) (v w : H1u u) :
    ⟪fieldOp X u v, w⟫ = innerU u (toH1 u v) (toH1 u w) - formV X (toH1 u v) (toH1 u w) := by
  rw [fieldOp, sub_apply, one_apply_eq_self, inner_sub_left, bsAdd_spec,
    inner_H1u hu]

theorem fieldOp_isSymmetric (X : Plane → ℝ) (u : ℝ) : (fieldOp X u).IsSymmetric := by
  intro v w
  show ⟪fieldOp X u v, w⟫ = ⟪v, fieldOp X u w⟫
  rw [fieldOp, sub_apply, sub_apply, one_apply_eq_self,
    one_apply_eq_self, inner_sub_left, inner_sub_right, bsAdd_spec,
    real_inner_comm (bsAdd X u w) v, bsAdd_spec, formV_comm X (toH1 u w)]

/-- The negative directions of the field block are the positive directions of `countForm X u`
(transported along the identity `H1u u ≃ H¹`). -/
theorem negIndex_fieldOp (X : Plane → ℝ) {u : ℝ} (hu : u ≠ 0) :
    negIndex (opForm (fieldOp X u)) = formIndex (Ioi 0) (countForm X u) := by
  set e : H1u u ≃ₗ[ℝ] H1 := (toH1 u).toLinearEquiv
  have h1 : negIndex (opForm (fieldOp X u)) =
      formIndex (Iio 0) (-(countForm X u).compl₁₂ e.toLinearMap e.toLinearMap) :=
    formIndex_congr fun v => by
      rw [opForm_apply, inner_fieldOp X hu, LinearMap.neg_apply, LinearMap.neg_apply,
        LinearMap.compl₁₂_apply, countForm_apply, innerU_apply]
      show _ = -(formV X (toH1 u v) (toH1 u v) - ⟪grad (toH1 u v), grad (toH1 u v)⟫ -
        u ^ 2 * ⟪toL2 (toH1 u v), toL2 (toH1 u v)⟫)
      ring
  rw [h1, formIndex_neg, Set.neg_Iio, neg_zero]
  exact formIndex_comp_equiv e

/-- **(CB3)** `n_−(A) ≤ N_X(u)` for the field block `A = fieldOp X u` (paper, lines 1635–1641
and 1654–1657: the negative directions of `A` are the positive directions of the block in `v`,
bounded by the exterior count). -/
theorem negIndex_fieldOp_le_negCount (X : Plane → ℝ) {u : ℝ} (hu : u ≠ 0) :
    negIndex (opForm (fieldOp X u)) ≤ negCount X u := by
  rw [negIndex_fieldOp X hu]
  exact formIndex_countForm_le_negCount X u

/-- **(CB3)** `n_−(A) = N_X(u)` for form-bounded `X`. -/
theorem negIndex_fieldOp_eq_negCount {X : Plane → ℝ} (hX : FormBounded X) {u : ℝ} (hu : u ≠ 0) :
    negIndex (opForm (fieldOp X u)) = negCount X u := by
  rw [negIndex_fieldOp X hu, negCount_eq_formIndex_countForm hX u]

/-! ### (CB4): invertibility of the field block -/

/-- **(CB4)** The field block is invertible when `−u²` is not an eigenvalue of `−Δ − X`, under
the hypotheses of `resolvent_spec` (Fredholm alternative for the compact `bsAdd X u`). -/
theorem isUnit_fieldOp {γ : ℝ} (hγ : 0 < γ) {X : Plane → ℝ}
    (hX : MemLp X (ENNReal.ofReal (1 + γ))) (hXm : Measurable X) (hX0 : ∀ x, 0 ≤ X x) {u : ℝ}
    (hu : 0 < u) (hgap : NoEigenAt X u) : IsUnit (fieldOp X u) :=
  isUnit_one_sub_bsAdd hγ ⟨hXm, hX0, hX⟩ hu hgap

/-- `−u²` is an eigenvalue of `−Δ − X` for at most countably many `u > 0`: each min–max value
`k_j²` is attained by at most one `u > 0`. -/
theorem countable_not_noEigenAt (X : Plane → ℝ) :
    {u : ℝ | 0 < u ∧ ¬ NoEigenAt X u}.Countable := by
  have hsub : {u : ℝ | 0 < u ∧ ¬ NoEigenAt X u} ⊆
      ⋃ j : ℕ, {u : ℝ | 0 < u ∧ kSq X j = ENNReal.ofReal (u ^ 2)} := by
    rintro u ⟨hu, hne⟩
    simp only [NoEigenAt, not_forall, not_not] at hne
    obtain ⟨j, -, hj⟩ := hne
    exact mem_iUnion.2 ⟨j, hu, hj⟩
  refine (countable_iUnion fun j => Subsingleton.countable ?_).mono hsub
  rintro a ⟨ha, hja⟩ b ⟨hb, hjb⟩
  have h := hja.symm.trans hjb
  rw [ENNReal.ofReal_eq_ofReal_iff (sq_nonneg a) (sq_nonneg b)] at h
  exact (sq_eq_sq₀ ha.le hb.le).1 h

/-- `NoEigenAt X u` for a.e. `u > 0`. -/
theorem ae_noEigenAt (X : Plane → ℝ) : ∀ᵐ u : ℝ, 0 < u → NoEigenAt X u := by
  filter_upwards [(countable_not_noEigenAt X).ae_notMem volume] with u hu hu0
  by_contra h
  exact hu ⟨hu0, h⟩

/-- At the momenta `u = κ e^x` of (sch) (paper, line 1652: "for a.e. real `x`"),
`NoEigenAt X (κ e^x)` holds for a.e. real `x`. -/
theorem ae_noEigenAt_mul_exp (X : Plane → ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᵐ x : ℝ, NoEigenAt X (κ * Real.exp x) := by
  have hc : ((fun x : ℝ => κ * Real.exp x) ⁻¹' {u : ℝ | 0 < u ∧ ¬ NoEigenAt X u}).Countable :=
    (countable_not_noEigenAt X).preimage fun a b h =>
      Real.exp_injective (mul_left_cancel₀ hκ.ne' h)
  filter_upwards [hc.ae_notMem volume] with x hx
  by_contra h
  exact hx ⟨mul_pos hκ (Real.exp_pos x), h⟩

/-! ### The Haynsworth splitting with the field block -/

/-- **Completing the square in the field** (paper, lines 1640–1641 and (sch), line 1654): for a
form `B` on `E × H1u u` with
`B((c, v), (c, v)) = M(c, c) + 2⟪Sc, v⟫_u − (⟪v, v⟫_u − ∫ X v²)` and `−u²` not an eigenvalue,
`n_≥(B) = N_X(u) + n_≥(M + ⟪A⁻¹S·, S·⟫_u)` with `A = fieldOp X u`. -/
theorem formIndex_Ici_block_fieldOp_eq {γ : ℝ} (hγ : 0 < γ) {X : Plane → ℝ}
    (hX : MemLp X (ENNReal.ofReal (1 + γ))) (hXm : Measurable X) (hX0 : ∀ x, 0 ≤ X x) {u : ℝ}
    (hu : 0 < u) (hgap : NoEigenAt X u) {E : Type*} [AddCommGroup E] [Module ℝ E]
    {M : LinearMap.BilinForm ℝ E} {S : E →ₗ[ℝ] H1u u} {B : LinearMap.BilinForm ℝ (E × H1u u)}
    (hB : ∀ c v, B (c, v) (c, v) = M c c + 2 * ⟪S c, v⟫ -
      (innerU u (toH1 u v) (toH1 u v) - formV X (toH1 u v) (toH1 u v))) :
    formIndex (Ici 0) B = negCount X u +
      formIndex (Ici 0) (M + (opForm (Ring.inverse (fieldOp X u))).compl₁₂ S S) := by
  have hB' : ∀ c v, B (c, v) (c, v) = M c c + 2 * ⟪S c, v⟫ - ⟪fieldOp X u v, v⟫ :=
    fun c v => by rw [hB, inner_fieldOp X hu.ne']
  rw [formIndex_Ici_block_eq (fieldOp_isSymmetric X u) (isUnit_fieldOp hγ hX hXm hX0 hu hgap) hB',
    negIndex_fieldOp_eq_negCount (formBounded_of_memLp hγ hXm hX) hu.ne']

/-- The Haynsworth splitting with the field block for the positive directions:
`n_+(B) = N_X(u) + n_+(M + ⟪A⁻¹S·, S·⟫_u)`. -/
theorem formIndex_Ioi_block_fieldOp_eq {γ : ℝ} (hγ : 0 < γ) {X : Plane → ℝ}
    (hX : MemLp X (ENNReal.ofReal (1 + γ))) (hXm : Measurable X) (hX0 : ∀ x, 0 ≤ X x) {u : ℝ}
    (hu : 0 < u) (hgap : NoEigenAt X u) {E : Type*} [AddCommGroup E] [Module ℝ E]
    {M : LinearMap.BilinForm ℝ E} {S : E →ₗ[ℝ] H1u u} {B : LinearMap.BilinForm ℝ (E × H1u u)}
    (hB : ∀ c v, B (c, v) (c, v) = M c c + 2 * ⟪S c, v⟫ -
      (innerU u (toH1 u v) (toH1 u v) - formV X (toH1 u v) (toH1 u v))) :
    formIndex (Ioi 0) B = negCount X u +
      formIndex (Ioi 0) (M + (opForm (Ring.inverse (fieldOp X u))).compl₁₂ S S) := by
  have hB' : ∀ c v, B (c, v) (c, v) = M c c + 2 * ⟪S c, v⟫ - ⟪fieldOp X u v, v⟫ :=
    fun c v => by rw [hB, inner_fieldOp X hu.ne']
  rw [formIndex_Ioi_block_eq (fieldOp_isSymmetric X u) (isUnit_fieldOp hγ hX hXm hX0 hu hgap) hB',
    negIndex_fieldOp_eq_negCount (formBounded_of_memLp hγ hXm hX) hu.ne']

end LTSmallExp.Comparison
