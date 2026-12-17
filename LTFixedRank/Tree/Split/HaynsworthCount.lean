import LTFixedRank.Matrix.Inertia
import LTFixedRank.Spectral.CompactMinMax

/-!
# Counting nonnegative directions through a Schur complement (any dimension)

Paper, Section 6.3, "the fast and slow eliminations subtract exactly `|F|` and zero". For a
symmetric form `⟪X x, x⟫` on a real inner product space `H`, a split `H = U ⊕ U'` (`U'` the
eliminated block) and a stationary lift `J : U → U'` (`⟪X (z + J z), u⟫ = 0` for `z ∈ U`,
`u ∈ U'`):

`haynsworth_count`: if the form is `≥ 0` on an `(m + k)`-dimensional subspace and has at most `m`
nonnegative directions on `U'`, then the Schur complement `z ↦ ⟪X (z + J z), z + J z⟫` is `≥ 0`
on a `k`-dimensional subspace of `U`.

This is `formIndex_eq_of_stationary_lift` (Haynsworth inertia additivity, no invertibility or
dimension assumptions) transported along `U × U' ≃ H`.
-/

open Module Set
open scoped InnerProductSpace

namespace LTFixedRank

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The form `⟪X x, y⟫` as a bilinear form. -/
noncomputable def innerForm (X : H →L[ℝ] H) : LinearMap.BilinForm ℝ H :=
  LinearMap.mk₂ ℝ (fun x y => ⟪X x, y⟫_ℝ)
    (fun x x' y => by rw [map_add, inner_add_left])
    (fun c x y => by rw [map_smul, real_inner_smul_left]; rfl)
    (fun x y y' => inner_add_right _ _ _)
    (fun c x y => by rw [real_inner_smul_right]; rfl)

@[simp] theorem innerForm_apply (X : H →L[ℝ] H) (x y : H) : innerForm X x y = ⟪X x, y⟫_ℝ := rfl

/-- A finite `k ≤ formIndex` is realized by a subspace of dimension at least `k`. -/
theorem exists_formOn_of_le_formIndex {E : Type*} [AddCommGroup E] [Module ℝ E] {R : Set ℝ}
    {B : LinearMap.BilinForm ℝ E} {k : ℕ} (hk : (k : ℕ∞) ≤ formIndex R B) :
    ∃ W : Submodule ℝ E, FiniteDimensional ℝ W ∧ FormOn R B W ∧ k ≤ finrank ℝ W := by
  by_contra hne
  push_neg at hne
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact absurd (hne ⊥ inferInstance formOn_bot) (by simp)
  have hle : formIndex R B ≤ ((k - 1 : ℕ) : ℕ∞) :=
    formIndex_le fun W hW hBW => by exact_mod_cast Nat.le_pred_of_lt (hne W hW hBW)
  have := hk.trans hle
  norm_cast at this
  omega

/-- **Haynsworth count.** -/
theorem haynsworth_count (X : H →L[ℝ] H) (hX : ∀ x y, ⟪X x, y⟫_ℝ = ⟪x, X y⟫_ℝ)
    (U U' : Submodule ℝ H) (hUU' : IsCompl U U')
    (J : U →ₗ[ℝ] U') (hJ : ∀ (z : U) (u : U'), ⟪X ((z : H) + J z), u⟫_ℝ = 0)
    {m k : ℕ} (hU' : formIndex (Ici 0) ((innerForm X).compl₁₂ U'.subtype U'.subtype) ≤ m)
    (V : Submodule ℝ H) (hV : finrank ℝ V = m + k) (hVpos : ∀ x ∈ V, 0 ≤ ⟪X x, x⟫_ℝ) :
    ∃ W : Submodule ℝ H, W ≤ U ∧ finrank ℝ W = k ∧
      ∀ z ∈ W, ∀ hz : z ∈ U, 0 ≤ ⟪X (z + J ⟨z, hz⟩), z + J ⟨z, hz⟩⟫_ℝ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · refine ⟨⊥, bot_le, by simp, fun z hz h0 => ?_⟩
    have hz0 : (⟨z, h0⟩ : U) = 0 := Subtype.ext ((Submodule.mem_bot ℝ).1 hz)
    rw [hz0, map_zero]
    simp [(Submodule.mem_bot ℝ).1 hz]
  let Ψ : (U × U') ≃ₗ[ℝ] H := Submodule.prodEquivOfIsCompl U U' hUU'
  have hΨ : ∀ a : U × U', Ψ a = (a.1 : H) + a.2 := fun a => rfl
  set B := (innerForm X).compl₁₂ Ψ.toLinearMap Ψ.toLinearMap with hBdef
  have hB : LinearMap.BilinForm.IsSymm B := by
    refine LinearMap.BilinForm.isSymm_def.2 fun a b => ?_
    simp only [hBdef, LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, innerForm_apply]
    rw [hX, real_inner_comm]
  have hJ' : ∀ (x : U) (z : U'), B (x, J x) (0, z) = 0 := by
    intro x z
    simp only [hBdef, LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, innerForm_apply, hΨ,
      Submodule.coe_zero, zero_add]
    exact hJ x z
  have hsplit := formIndex_eq_of_stationary_lift (R := Ici 0) hB J hJ'
  have hinr : B.compl₁₂ (LinearMap.inr ℝ U U') (LinearMap.inr ℝ U U') =
      (innerForm X).compl₁₂ U'.subtype U'.subtype := by
    ext u v
    simp [hBdef, hΨ]
  rw [hinr] at hsplit
  have hcomp : formIndex (Ici 0) B = formIndex (Ici 0) (innerForm X) :=
    formIndex_comp_equiv (R := Ici 0) (B := innerForm X) Ψ
  have hVfd : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  have hVform : FormOn (Ici 0) (innerForm X) V := fun x hx _ => by
    simpa using hVpos x hx
  have hmk : ((m + k : ℕ) : ℕ∞) ≤ formIndex (Ici 0) (innerForm X) := by
    rw [← hV]; exact le_formIndex V hVform
  rw [← hcomp, hsplit] at hmk
  have hS : (k : ℕ∞) ≤ formIndex (Ici 0) (B.compl₁₂ (liftGraph J) (liftGraph J)) := by
    have h2 := hmk.trans (add_le_add le_rfl hU')
    push_cast at h2
    rw [add_comm (m : ℕ∞)] at h2
    exact (ENat.add_le_add_iff_right (ENat.coe_ne_top m)).1 h2
  obtain ⟨W', hW'fd, hW'form, hW'k⟩ := exists_formOn_of_le_formIndex hS
  set W'' := W'.map U.subtype
  have hW''rank : finrank ℝ W'' = finrank ℝ W' := Submodule.finrank_map_subtype_eq U W'
  have := hW'fd
  have : FiniteDimensional ℝ W'' := inferInstance
  obtain ⟨W, hWW, hWk⟩ := exists_le_finrank_eq W'' (k := k) (by rw [hW''rank]; exact hW'k)
  refine ⟨W, hWW.trans (Submodule.map_subtype_le U W'), hWk, fun z hzW hz => ?_⟩
  obtain ⟨e, he, rfl⟩ := Submodule.mem_map.1 (hWW hzW)
  have he' : (⟨(U.subtype e), hz⟩ : U) = e := Subtype.ext rfl
  rw [he']
  by_cases h0 : e = 0
  · subst h0; simp
  · have := hW'form e he h0
    simpa [hBdef, hΨ, inner_add_left] using this

end LTFixedRank
