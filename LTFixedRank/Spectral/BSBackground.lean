import LTFixedRank.Spectral.AbstractInertia
import LTFixedRank.Spectral.Resolvent
import LTFixedRank.Spectral.Resolvent.Extensions
import LTFixedRank.Spectral.BSBackgroundEq

/-!
# Background Birman–Schwinger operator and background inertia

For a background `W` with no eigenvalue at `-u²`, `A = 1 - bsAdd W u` is invertible on `H1u u`
(`isUnit_one_sub_bsAdd`, Fredholm alternative), and `bgOp W Y u = S_Y A⁻¹ S_Y†` is the operator
`√Y R_u^W √Y` written through the form side (`S_Y = bsSqrt Y u`).

* `bs_inertia_of_integrable`: the number of eigenvalues `≤ -u²` of `-Δ - W - Y` is the number of eigenvalues
  `< -u²` of `-Δ - W` plus the number of eigenvalues `≥ 1` of `√Y R_u^W √Y`. Proof: Schur
  complement inertia for the block form `[[A, S†], [S, 1]]` (`nonposIndex_schur`).
* `bsBg_eq_bgOp`: the kernel operator `bsBg` (kernel `√Y Γ_u^W √Y`) is `bgOp`.
-/

open MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LTFixedRank

variable {γ : ℝ} {W Y : Plane → ℝ} {u : ℝ}

/-- `(1 - bsAdd W u)⁻¹` on `H1u u` (`Ring.inverse`, `0` if not invertible). -/
def bgInv (W : Plane → ℝ) (u : ℝ) : H1u u →L[ℝ] H1u u := Ring.inverse (1 - bsAdd W u)

/-- The background Birman–Schwinger operator through the form side,
`S_Y (1 - bsAdd W u)⁻¹ S_Y†`. -/
def bgOp (W Y : Plane → ℝ) (u : ℝ) : L2 →L[ℝ] L2 :=
  bsSqrt Y u ∘L bgInv W u ∘L adjoint (bsSqrt Y u)

/-! ### Additivity and vanishing of `formV` and `bsAdd` -/

theorem formV_add' (hW : SqrtMulOK W) (hY : SqrtMulOK Y) (hWY : SqrtMulOK (W + Y)) (f g : H1) :
    formV (W + Y) f g = formV W f g + formV Y f g := by
  rw [formV_apply hWY.2.2, formV_apply hW.2.2, formV_apply hY.2.2,
    ← integral_add (hW.2.2.1 f g) (hY.2.2.1 f g)]
  congr 1
  funext x
  simp only [Pi.add_apply]
  ring

theorem bsAdd_add (hW : SqrtMulOK W) (hY : SqrtMulOK Y) (hWY : SqrtMulOK (W + Y)) :
    bsAdd (W + Y) u = bsAdd W u + bsAdd Y u := by
  refine ContinuousLinearMap.ext fun x => ext_inner_right ℝ fun y => ?_
  rw [add_apply, inner_add_left, bsAdd_spec, bsAdd_spec, bsAdd_spec, formV_add' hW hY hWY]

theorem formV_eq_zero_of_ae (hW : W =ᵐ[volume] 0) : formV W = 0 := by
  by_cases hB : FormBounded W
  · refine ContinuousLinearMap.ext fun f => ContinuousLinearMap.ext fun g => ?_
    rw [formV_apply hB]
    simp only [zero_apply]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hW] with x hx
    simp [hx]
  · simp [formV, hB]

theorem bsAdd_eq_zero_of_ae (hW : W =ᵐ[volume] 0) : bsAdd W u = 0 := by
  refine ContinuousLinearMap.ext fun x => ext_inner_right ℝ fun y => ?_
  rw [bsAdd_spec, formV_eq_zero_of_ae hW]
  simp

theorem kSq_eq_zero_of_ae (hW : W =ᵐ[volume] 0) {j : ℕ} (hj : 1 ≤ j) : kSq W j = 0 := by
  refine le_antisymm ?_ bot_le
  refine iSup_le fun F => iSup_le fun _ => iSup_le fun hFn => ?_
  have hne : F ≠ ⊥ := by rintro rfl; simp at hFn; omega
  obtain ⟨f, hf, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine (iInf₂_le f hf).trans ((iInf_le _ h0).trans (le_of_eq ?_))
  rw [ENNReal.ofReal_eq_zero]
  have hE : 0 ≤ energy W f := by
    rw [energy]
    have h1 : ∫ x, W x * f x ^ 2 = 0 := integral_eq_zero_of_ae (by
      filter_upwards [hW] with x hx; simp [hx])
    rw [h1, sub_zero]
    exact integral_nonneg fun x => sq_nonneg _
  have hm : 0 ≤ massSq f := integral_nonneg fun x => sq_nonneg _
  have := div_nonneg hE hm
  linarith

theorem BSData.admissible_or_ae_zero (hW : BSData γ W) :
    Admissible γ W ∨ W =ᵐ[volume] 0 := by
  by_cases h : W =ᵐ[volume] 0
  · exact Or.inr h
  · exact Or.inl ⟨hW.1, hW.2.1, hW.2.2, h⟩

theorem Admissible.add_left (hW : BSData γ W) (hY : Admissible γ Y) : Admissible γ (W + Y) := by
  refine ⟨hW.1.add hY.1, fun x => add_nonneg (hW.2.1 x) (hY.2.1 x), hW.2.2.add hY.2.2.1, ?_⟩
  intro h
  apply hY.2.2.2
  filter_upwards [h] with x hx
  have := hW.2.1 x
  have := hY.2.1 x
  simp only [Pi.add_apply, Pi.zero_apply] at hx ⊢
  linarith

/-! ### Invertibility of `1 - bsAdd W u` -/

/-- Eigenvalues of `bsAdd V u` equal to one are crossings `kSq V j = u²`. -/
theorem kSq_eq_of_eig_eq_one (hγ : 0 < γ) (hV : Admissible γ W) (hu : 0 < u) {j : ℕ}
    (hj : 1 ≤ j) (h : eig (bsAdd W u) j = 1) : kSq W j = ENNReal.ofReal (u ^ 2) := by
  have heig := eig_bsMul_eq_eig_bsAdd hγ hV.bsData hu j
  have h1 := (bs_count hγ hV hu hj).2 (by rw [heig, h])
  have h2 : ¬ ENNReal.ofReal (u ^ 2) < kSq W j := fun hlt => by
    have := (bs_count_lt hγ hV hu hj).1 hlt
    rw [heig, h] at this
    exact lt_irrefl _ this
  exact le_antisymm (not_lt.1 h2) h1

theorem isUnit_one_sub_bsAdd (hγ : 0 < γ) (hW : BSData γ W) (hu : 0 < u)
    (hgap : NoEigenAt W u) : IsUnit (1 - bsAdd W u) := by
  have hc := bsAdd_isCompact hγ hW hu
  have hT := bsAdd_isPositive (u := u) (hW.sqrtMulOK hγ)
  rcases IsCompactOperator.hasEigenvalue_or_mem_resolventSet hc one_ne_zero with h | h
  · exfalso
    obtain ⟨x, hx⟩ := h.exists_hasEigenvector
    have hx0 : x ≠ 0 := hx.2
    have hTx : bsAdd W u x = x := by
      have := Module.End.mem_eigenspace_iff.1 hx.1
      simpa using this
    rcases hW.admissible_or_ae_zero with hA | h0
    · obtain ⟨j, hj, hje⟩ := exists_eig_eq_one hT hc hx0 hTx
      exact hgap j hj (kSq_eq_of_eig_eq_one hγ hA hu hj hje)
    · rw [bsAdd_eq_zero_of_ae h0, zero_apply] at hTx
      exact hx0 hTx.symm
  · rw [spectrum.mem_resolventSet_iff, map_one] at h
    exact h

/-! ### Counting -/

theorem nonposIndex_bsAdd (hγ : 0 < γ) (hV : Admissible γ W) (hu : 0 < u) :
    nonposIndex (opForm (1 - bsAdd W u)) =
      {j : ℕ | 1 ≤ j ∧ ENNReal.ofReal (u ^ 2) ≤ kSq W j}.encard := by
  rw [nonposIndex_opForm_one_sub (bsAdd_isPositive (hV.sqrtMulOK hγ)).isSymmetric
    (bsAdd_isCompact hγ hV.bsData hu), count]
  congr 1
  ext j
  simp only [Set.mem_ofPred_eq]
  refine and_congr_right fun hj => ?_
  rw [bs_count hγ hV hu hj, eig_bsMul_eq_eig_bsAdd hγ hV.bsData hu]

theorem nonposIndex_bsAdd_bg (hγ : 0 < γ) (hW : BSData γ W) (hu : 0 < u)
    (hgap : NoEigenAt W u) :
    nonposIndex (opForm (1 - bsAdd W u)) =
      {j : ℕ | 1 ≤ j ∧ ENNReal.ofReal (u ^ 2) < kSq W j}.encard := by
  rcases hW.admissible_or_ae_zero with hA | h0
  · rw [nonposIndex_bsAdd hγ hA hu]
    congr 1
    ext j
    simp only [Set.mem_ofPred_eq]
    refine and_congr_right fun hj => ⟨fun h => lt_of_le_of_ne h (hgap j hj).symm, le_of_lt⟩
  · have hset : {j : ℕ | 1 ≤ j ∧ ENNReal.ofReal (u ^ 2) < kSq W j} = ∅ := by
      ext j
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hj
      rw [kSq_eq_zero_of_ae h0 hj]
      exact not_lt.2 bot_le
    rw [hset, Set.encard_empty, bsAdd_eq_zero_of_ae h0, sub_zero]
    refine nonposIndex_eq_zero fun x hx => ?_
    rw [opForm_apply, one_apply_eq_self, real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.2 hx) 2

theorem bgOp_isSymmetric (hγ : 0 < γ) (hW : BSData γ W) (hu : 0 < u)
    (hgap : NoEigenAt W u) : (bgOp W Y u).IsSymmetric := by
  have hA : (1 - bsAdd W u).IsSymmetric := by
    intro x y
    have h := (bsAdd_isPositive (u := u) (hW.sqrtMulOK hγ)).isSymmetric x y
    simp only [coe_coe, sub_apply, one_apply_eq_self, inner_sub_left, inner_sub_right] at h ⊢
    rw [h]
  exact isSymmetric_sandwich (isSymmetric_inverse hA (isUnit_one_sub_bsAdd hγ hW hu hgap)) _

theorem bgOp_isCompact (hγ : 0 < γ) (hY : BSData γ Y) (hu : 0 < u) :
    IsCompactOperator (bgOp W Y u) := by
  rw [bgOp, coe_comp]
  exact (isCompactOperator_bsSqrt hγ hY hu).comp_clm _

/-- **Background inertia**, through the form side. -/
theorem bs_inertia_bgOp (hγ : 0 < γ) (hW : MemLp W (ENNReal.ofReal (1 + γ))) (hWm : Measurable W)
    (hW0 : ∀ x, 0 ≤ W x) (hY : Admissible γ Y) (hu : 0 < u) (hgap : NoEigenAt W u) :
    {j : ℕ | 1 ≤ j ∧ ENNReal.ofReal (u ^ 2) ≤ kSq (W + Y) j}.encard =
      {j : ℕ | 1 ≤ j ∧ ENNReal.ofReal (u ^ 2) < kSq W j}.encard + count (bgOp W Y u) 1 := by
  have hWD : BSData γ W := ⟨hWm, hW0, hW⟩
  have hWY := Admissible.add_left hWD hY
  have hAu := isUnit_one_sub_bsAdd hγ hWD hu hgap
  have hA : (1 - bsAdd W u).IsSymmetric := by
    intro x y
    have h := (bsAdd_isPositive (u := u) (hWD.sqrtMulOK hγ)).isSymmetric x y
    simp only [coe_coe, sub_apply, one_apply_eq_self, inner_sub_left, inner_sub_right] at h ⊢
    rw [h]
  have hschur := nonposIndex_schur hA hAu (bsSqrt Y u)
  have hsub : 1 - bsAdd W u - adjoint (bsSqrt Y u) ∘L bsSqrt Y u = 1 - bsAdd (W + Y) u := by
    rw [adjoint_bsSqrt_comp (hY.sqrtMulOK hγ),
      bsAdd_add (hWD.sqrtMulOK hγ) (hY.sqrtMulOK hγ) (hWY.sqrtMulOK hγ)]
    abel
  rw [hsub, nonposIndex_bsAdd hγ hWY hu, nonposIndex_bsAdd_bg hγ hWD hu hgap] at hschur
  rw [hschur, add_comm]
  congr 1
  exact nonposIndex_opForm_one_sub (bgOp_isSymmetric hγ hWD hu hgap)
    (bgOp_isCompact hγ hY.bsData hu)

/-- **Analytic input** (resolvent kernel): the kernel operator `√Y Γ_u^W √Y` is
`S_Y (1 - bsAdd W u)⁻¹ S_Y†`. -/
theorem bsBg_eq_bgOp (hγ : 0 < γ) (hW : MemLp W (ENNReal.ofReal (1 + γ))) (hW1 : Integrable W)
    (hWm : Measurable W) (hW0 : ∀ x, 0 ≤ W x) (hY : Admissible γ Y) (hu : 0 < u)
    (hgap : NoEigenAt W u) :
    bsBg W Y u = bgOp W Y u :=
  bsBg_eq_bsSqrt_comp hγ ⟨hWm, hW0, hW⟩ hW1 hY.bsData hu hgap

/-- Background inertia: the number of eigenvalues `≤ -u²` of `-Δ - W - Y` is the number of
eigenvalues `< -u²` of `-Δ - W` plus the number of eigenvalues `≥ 1` of `√Y R_u^W √Y`.
(Replaces the interface `bs_inertia` of `Spectral/Resolvent.lean`, which lacks `Integrable W`.) -/
theorem bs_inertia_of_integrable (hγ : 0 < γ) (hW : MemLp W (ENNReal.ofReal (1 + γ))) (hW1 : Integrable W)
    (hWm : Measurable W) (hW0 : ∀ x, 0 ≤ W x) (hY : Admissible γ Y) (hu : 0 < u)
    (hgap : NoEigenAt W u) :
    {j : ℕ | 1 ≤ j ∧ ENNReal.ofReal (u ^ 2) ≤ kSq (W + Y) j}.encard =
      {j : ℕ | 1 ≤ j ∧ ENNReal.ofReal (u ^ 2) < kSq W j}.encard + count (bsBg W Y u) 1 := by
  rw [bsBg_eq_bgOp hγ hW hW1 hWm hW0 hY hu hgap]
  exact bs_inertia_bgOp hγ hW hWm hW0 hY hu hgap

end LTFixedRank
