import LTFixedRank.Spectral.AbstractBS
import LTFixedRank.Matrix.Inertia

/-!
# Inertia of operator forms and the Schur complement identity

For a bounded operator `T` on a real Hilbert space, `opForm T` is the bilinear form
`x, y ↦ ⟪T x, y⟫`. For a compact symmetric `T`, the number of nonpositive directions of
`opForm (1 - T)` is `count T 1` (`nonposIndex_opForm_one_sub`).

`nonposIndex_schur`: for a symmetric invertible `A` on `H` and `S : H →L[ℝ] K`,
`n_≤(A - S† S) = n_≤(1 - S A⁻¹ S†) + n_≤(A)` (Haynsworth for the block form
`[[A, S†], [S, 1]]`).
-/

open scoped RealInnerProductSpace
open ContinuousLinearMap Set

noncomputable section

namespace LTFixedRank

section General

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem formIndex_congr {R : Set ℝ} {B B' : LinearMap.BilinForm ℝ E} (h : ∀ x, B x x = B' x x) :
    formIndex R B = formIndex R B' := by
  have hF : FormOn R B = FormOn R B' := by
    funext W; simp only [FormOn, h]
  unfold formIndex
  rw [hF]

theorem le_formIndex_iff {R : Set ℝ} {B : LinearMap.BilinForm ℝ E} (n : ℕ) :
    (n : ℕ∞) ≤ formIndex R B ↔
      ∃ W : Submodule ℝ E, Module.finrank ℝ W = n ∧ FiniteDimensional ℝ W ∧ FormOn R B W := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨⊥, finrank_bot ℝ E, inferInstance, formOn_bot⟩
    have hlt : ((n - 1 : ℕ) : ℕ∞) < formIndex R B :=
      lt_of_lt_of_le (by exact_mod_cast (by omega : n - 1 < n)) h
    obtain ⟨⟨W, hWd, hW⟩, hlt'⟩ := lt_iSup_iff.1 hlt
    have hWn : n ≤ Module.finrank ℝ W := by
      have : n - 1 < Module.finrank ℝ W := by exact_mod_cast hlt'
      omega
    obtain ⟨U, hUW, hUn⟩ := exists_le_finrank_eq' W hWn
    exact ⟨U, hUn, Submodule.finiteDimensional_of_le hUW, fun x hx h0 => hW x (hUW hx) h0⟩
  · rintro ⟨W, hWn, hWd, hW⟩
    rw [← hWn]
    exact le_formIndex W hW

theorem nonposIndex_eq_zero {B : LinearMap.BilinForm ℝ E} (h : ∀ x, x ≠ 0 → 0 < B x x) :
    nonposIndex B = 0 := by
  refine le_antisymm (formIndex_le fun W _ hW => ?_) bot_le
  have : W = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    by_contra h0
    have := hW x hx h0
    simp only [mem_Iic] at this
    linarith [h x h0]
  subst this
  simp

end General

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The bilinear form `x, y ↦ ⟪T x, y⟫`. -/
def opForm (T : H →L[ℝ] H) : LinearMap.BilinForm ℝ H :=
  LinearMap.mk₂ ℝ (fun x y => ⟪T x, y⟫)
    (fun x x' y => by rw [map_add, inner_add_left])
    (fun c x y => by rw [map_smul, real_inner_smul_left, smul_eq_mul])
    (fun x y y' => by rw [inner_add_right])
    (fun c x y => by rw [real_inner_smul_right, smul_eq_mul])

@[simp] theorem opForm_apply (T : H →L[ℝ] H) (x y : H) : opForm T x y = ⟪T x, y⟫ := rfl

theorem formOn_opForm_one_sub_iff {T : H →L[ℝ] H} {W : Submodule ℝ H} :
    FormOn (Iic 0) (opForm (1 - T)) W ↔ ∀ x ∈ W, 1 * ‖x‖ ^ 2 ≤ ⟪T x, x⟫ := by
  have key : ∀ x, opForm (1 - T) x x = ‖x‖ ^ 2 - ⟪T x, x⟫ := fun x => by
    rw [opForm_apply, sub_apply, ContinuousLinearMap.one_apply, inner_sub_left, real_inner_self_eq_norm_sq]
  constructor
  · intro h x hx
    rcases eq_or_ne x 0 with rfl | h0
    · simp
    have := h x hx h0
    rw [mem_Iic, key] at this
    linarith
  · intro h x hx _
    rw [mem_Iic, key]
    linarith [h x hx]

theorem formOn_opForm_one_sub_neg_iff {T : H →L[ℝ] H} {W : Submodule ℝ H} :
    FormOn (Iio 0) (opForm (1 - T)) W ↔ ∀ x ∈ W, x ≠ 0 → 1 * ‖x‖ ^ 2 < ⟪T x, x⟫ := by
  have key : ∀ x, opForm (1 - T) x x = ‖x‖ ^ 2 - ⟪T x, x⟫ := fun x => by
    rw [opForm_apply, sub_apply, ContinuousLinearMap.one_apply, inner_sub_left, real_inner_self_eq_norm_sq]
  refine forall₂_congr fun x _ => imp_congr_right fun _ => ?_
  rw [mem_Iio, key, one_mul, sub_neg]

/-- For compact symmetric `T`, the nonpositive directions of `1 - T` are counted by
`count T 1`. -/
theorem nonposIndex_opForm_one_sub {T : H →L[ℝ] H} (hT : T.IsSymmetric)
    (hc : IsCompactOperator T) : nonposIndex (opForm (1 - T)) = count T 1 := by
  symm
  apply encard_eq_of_forall_le_iff
  intro n hn
  rw [le_formIndex_iff, le_eig_iff_of_isSymmetric hT hc hn one_pos]
  constructor
  · rintro ⟨W, hWn, -, hW⟩
    exact ⟨W, hWn, formOn_opForm_one_sub_iff.1 hW⟩
  · rintro ⟨W, hWn, hW⟩
    exact ⟨W, hWn, Module.finite_of_finrank_pos (by omega), formOn_opForm_one_sub_iff.2 hW⟩

/-- For compact positive `T`, the negative directions of `1 - T` count the eigenvalues `> 1`. -/
theorem negIndex_opForm_one_sub {T : H →L[ℝ] H} (hT : T.IsPositive) (hc : IsCompactOperator T) :
    negIndex (opForm (1 - T)) = {j : ℕ | 1 ≤ j ∧ 1 < eig T j}.encard := by
  symm
  apply encard_eq_of_forall_le_iff
  intro n hn
  rw [le_formIndex_iff, one_lt_eig_iff hT hc hn zero_le_one]
  constructor
  · rintro ⟨W, hWn, -, hW⟩
    exact ⟨W, hWn, fun x hx h0 => by simpa using formOn_opForm_one_sub_neg_iff.1 hW x hx h0⟩
  · rintro ⟨W, hWn, hW⟩
    exact ⟨W, hWn, Module.finite_of_finrank_pos (by omega),
      formOn_opForm_one_sub_neg_iff.2 fun x hx h0 => by simpa using hW x hx h0⟩

/-- A compact positive `T` with `T x = x` for some `x ≠ 0` has an index `j` with
`eig T j = 1`. -/
theorem exists_eig_eq_one {T : H →L[ℝ] H} (hT : T.IsPositive) (hc : IsCompactOperator T)
    {x : H} (hx0 : x ≠ 0) (hx : T x = x) : ∃ j, 1 ≤ j ∧ eig T j = 1 := by
  by_contra hne
  push Not at hne
  have hset : {j : ℕ | 1 ≤ j ∧ 1 ≤ eig T j} = {j : ℕ | 1 ≤ j ∧ 1 < eig T j} := by
    ext j
    simp only [mem_ofPred_eq]
    exact ⟨fun ⟨h1, h⟩ => ⟨h1, lt_of_le_of_ne h (hne j h1).symm⟩, fun ⟨h1, h⟩ => ⟨h1, h.le⟩⟩
  have hfin : count T 1 < ⊤ := count_lt_top hT hc one_pos
  have heq : nonposIndex (opForm (1 - T)) = negIndex (opForm (1 - T)) := by
    rw [nonposIndex_opForm_one_sub hT.isSymmetric hc, negIndex_opForm_one_sub hT hc, count,
      hset]
  -- a maximal negative subspace, enlarged by `x`
  obtain ⟨m, hm⟩ : ∃ m : ℕ, negIndex (opForm (1 - T)) = m := by
    rw [← heq, nonposIndex_opForm_one_sub hT.isSymmetric hc]
    exact ⟨(count T 1).toNat, (ENat.natCast_toNat hfin.ne).symm⟩
  obtain ⟨N, hNm, hNd, hN⟩ := (le_formIndex_iff m).1 hm.symm.le
  have hxN : x ∉ N := fun h => by
    have := hN x h hx0
    simp only [opForm_apply, sub_apply, ContinuousLinearMap.one_apply, hx, sub_self, inner_zero_left, mem_Iio,
      lt_irrefl] at this
  let N' := N ⊔ Submodule.span ℝ {x}
  have hN'd : FiniteDimensional ℝ N' := inferInstance
  have hN'n : Module.finrank ℝ N' = m + 1 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq N (Submodule.span ℝ {x})
    have h2 : N ⊓ Submodule.span ℝ {x} = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro y ⟨hyN, hyx⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hyx
      by_contra h0
      have hc : c ≠ 0 := by rintro rfl; simp at h0
      exact hxN (by simpa [hc] using N.smul_mem c⁻¹ hyN)
    rw [h2, finrank_bot, add_zero, finrank_span_singleton hx0, hNm] at h1
    exact h1
  have hN' : FormOn (Iic 0) (opForm (1 - T)) N' := by
    rw [formOn_opForm_one_sub_iff]
    intro y hy
    obtain ⟨n, hn, z, hz, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    have hnn : ‖n‖ ^ 2 ≤ ⟪T n, n⟫ := by
      rcases eq_or_ne n 0 with rfl | h0
      · simp
      have := (formOn_opForm_one_sub_neg_iff.1 hN) n hn h0
      linarith
    have hsym : ⟪T n, c • x⟫ = ⟪n, c • x⟫ := by
      rw [hT.inner_left_eq_inner_right, map_smul, hx]
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, map_smul, hx, hsym,
      ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_comm n (c • x)]
    rw [← real_inner_self_eq_norm_sq] at hnn
    linarith
  have heq' : formIndex (Iic 0) (opForm (1 - T)) = m := heq.trans hm
  have := le_formIndex N' hN'
  rw [hN'n, heq'] at this
  norm_cast at this
  omega

end Hilbert

section Schur

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- The block form `[[A, S†], [S, 1]]` on `H × K`. -/
def blockForm (A : H →L[ℝ] H) (S : H →L[ℝ] K) : LinearMap.BilinForm ℝ (H × K) :=
  LinearMap.mk₂ ℝ (fun p q => ⟪A p.1, q.1⟫ + ⟪S p.1, q.2⟫ + ⟪p.2, S q.1⟫ + ⟪p.2, q.2⟫)
    (fun p p' q => by
      simp only [Prod.fst_add, Prod.snd_add, map_add, inner_add_left]; ring)
    (fun c p q => by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, real_inner_smul_left, smul_eq_mul]
      ring)
    (fun p q q' => by
      simp only [Prod.fst_add, Prod.snd_add, map_add, inner_add_right]; ring)
    (fun c p q => by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, real_inner_smul_right, smul_eq_mul]
      ring)

@[simp] theorem blockForm_apply (A : H →L[ℝ] H) (S : H →L[ℝ] K) (p q : H × K) :
    blockForm A S p q = ⟪A p.1, q.1⟫ + ⟪S p.1, q.2⟫ + ⟪p.2, S q.1⟫ + ⟪p.2, q.2⟫ := rfl

theorem blockForm_isSymm {A : H →L[ℝ] H} (hA : A.IsSymmetric) (S : H →L[ℝ] K) :
    (blockForm A S).IsSymm := by
  refine LinearMap.BilinForm.isSymm_def.2 fun p q => ?_
  simp only [blockForm_apply, RingHom.id_apply]
  have h := hA p.1 q.1
  simp only [coe_coe] at h
  rw [h, real_inner_comm (A q.1), real_inner_comm (S p.1), real_inner_comm p.2 (S q.1),
    real_inner_comm p.2 q.2]
  ring

/-- **Schur complement inertia**: `n_≤(A - S† S) = n_≤(1 - S A⁻¹ S†) + n_≤(A)` for symmetric
invertible `A`. -/
theorem nonposIndex_schur {A : H →L[ℝ] H} (hA : A.IsSymmetric) (hAu : IsUnit A)
    (S : H →L[ℝ] K) :
    nonposIndex (opForm (A - adjoint S ∘L S)) =
      nonposIndex (opForm (1 - S ∘L Ring.inverse A ∘L adjoint S)) + nonposIndex (opForm A) := by
  set Ai := Ring.inverse A
  have hAAi : A ∘L Ai = 1 := Ring.mul_inverse_cancel A hAu
  have hB := blockForm_isSymm hA S
  -- eliminate the `K`-block
  have h1 := formIndex_eq_of_stationary_lift (R := Iic 0) hB (-(S : H →ₗ[ℝ] K)) (fun x z => by
    simp only [blockForm_apply, liftGraph_apply, LinearMap.neg_apply, coe_coe, map_zero,
      inner_zero_right, inner_neg_left]
    ring)
  have hK0 : formIndex (Iic 0)
      ((blockForm A S).compl₁₂ (LinearMap.inr ℝ H K) (LinearMap.inr ℝ H K)) = 0 := by
    refine nonposIndex_eq_zero fun z hz => ?_
    simp only [LinearMap.compl₁₂_apply, LinearMap.coe_inr, blockForm_apply, map_zero,
      inner_zero_left, inner_zero_right, zero_add, real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.2 hz) 2
  rw [hK0, add_zero] at h1
  -- eliminate the `H`-block
  have h2 := formIndex_eq_of_stationary_lift' (R := Iic 0) hB
    (-((Ai ∘L adjoint S : K →L[ℝ] H) : K →ₗ[ℝ] H)) (fun x z => by
      simp only [blockForm_apply, liftGraph'_apply, LinearMap.neg_apply, coe_coe, map_neg,
        inner_zero_right, add_zero, inner_neg_left]
      have : A (Ai (adjoint S z)) = adjoint S z := by
        rw [← comp_apply, hAAi, ContinuousLinearMap.one_apply]
      rw [comp_apply, this, adjoint_inner_left]
      ring)
  rw [h1] at h2
  have e1 : formIndex (Iic 0) ((blockForm A S).compl₁₂ (liftGraph (-(S : H →ₗ[ℝ] K)))
      (liftGraph (-(S : H →ₗ[ℝ] K)))) = nonposIndex (opForm (A - adjoint S ∘L S)) := by
    refine formIndex_congr fun x => ?_
    simp only [LinearMap.compl₁₂_apply, liftGraph_apply, LinearMap.neg_apply, coe_coe,
      blockForm_apply, opForm_apply, sub_apply, comp_apply, inner_sub_left,
      adjoint_inner_left, inner_neg_left, inner_neg_right, neg_neg]
    ring
  have e2 : formIndex (Iic 0) ((blockForm A S).compl₁₂
      (liftGraph' (-((Ai ∘L adjoint S : K →L[ℝ] H) : K →ₗ[ℝ] H)))
      (liftGraph' (-((Ai ∘L adjoint S : K →L[ℝ] H) : K →ₗ[ℝ] H)))) =
      nonposIndex (opForm (1 - S ∘L Ai ∘L adjoint S)) := by
    refine formIndex_congr fun z => ?_
    have : A (Ai (adjoint S z)) = adjoint S z := by
      rw [← comp_apply, hAAi, ContinuousLinearMap.one_apply]
    simp only [LinearMap.compl₁₂_apply, liftGraph'_apply, LinearMap.neg_apply, coe_coe,
      blockForm_apply, opForm_apply, sub_apply, ContinuousLinearMap.one_apply, comp_apply, map_neg, inner_neg_left,
      inner_neg_right, inner_sub_left, this, adjoint_inner_left, real_inner_self_eq_norm_sq]
    rw [real_inner_comm z (S (Ai (adjoint S z)))]
    ring
  have e3 : formIndex (Iic 0) ((blockForm A S).compl₁₂ (LinearMap.inl ℝ H K)
      (LinearMap.inl ℝ H K)) = nonposIndex (opForm A) := by
    refine formIndex_congr fun x => ?_
    simp [blockForm_apply]
  rw [e1, e2, e3] at h2
  exact h2

theorem isSymmetric_inverse {A : H →L[ℝ] H} (hA : A.IsSymmetric) (hAu : IsUnit A) :
    (Ring.inverse A).IsSymmetric := by
  intro x y
  have hAAi : A ∘L Ring.inverse A = 1 := Ring.mul_inverse_cancel A hAu
  have hx : x = A (Ring.inverse A x) := by rw [← comp_apply, hAAi, ContinuousLinearMap.one_apply]
  have hy : y = A (Ring.inverse A y) := by rw [← comp_apply, hAAi, ContinuousLinearMap.one_apply]
  have h := hA (Ring.inverse A x) (Ring.inverse A y)
  simp only [coe_coe] at h ⊢
  conv_rhs => rw [hx]
  conv_lhs => rw [hy]
  rw [h, real_inner_comm]

theorem isSymmetric_sandwich {A : H →L[ℝ] H} (hA : A.IsSymmetric) (S : H →L[ℝ] K) :
    (S ∘L A ∘L adjoint S).IsSymmetric := by
  intro x y
  have h := hA (adjoint S x) (adjoint S y)
  simp only [coe_coe, comp_apply] at h ⊢
  rw [← adjoint_inner_right, h, adjoint_inner_left]

end Schur

end LTFixedRank
