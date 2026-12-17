import Mathlib

/-!
# Variational inertia of symmetric bilinear forms

For a real bilinear form `B` on a real vector space `E` and a set of values `R ⊆ ℝ`,
`formIndex R B` is the supremum (in `ℕ∞`) of the dimensions of finite-dimensional subspaces
`W` with `B x x ∈ R` for every nonzero `x ∈ W`. With `R = Iio 0` this is the number of negative
directions `n₋(B)`, with `R = Iic 0` the number of nonpositive directions `n_≤(B)`.

Main results:
* `formIndex_eq_card_of_isOrthoᵢ`: in finite dimensions the index is the number of basis
  vectors of an orthogonal basis with `B (v i) (v i) ∈ R` (Sylvester's law of inertia).
* `formIndex_sumForm`: the index is additive for orthogonal direct sums `E × F`.
* `formIndex_eq_of_stationary_lift`: Schur complement (Haynsworth) inertia additivity for a
  symmetric form on `E × F` with a stationary lift `J : E → F`; this works in any dimension.
-/

open Module Set

namespace LTFixedRank

/-- Sets of values for which the index is well behaved: `R` and its complement are both
closed under addition and under multiplication by positive scalars. -/
class SignSet (R : Set ℝ) : Prop where
  add_mem : ∀ a ∈ R, ∀ b ∈ R, a + b ∈ R
  mul_mem : ∀ a ∈ R, ∀ c : ℝ, 0 < c → c * a ∈ R
  add_mem_compl : ∀ a ∉ R, ∀ b ∉ R, a + b ∉ R
  mul_mem_compl : ∀ a ∉ R, ∀ c : ℝ, 0 < c → c * a ∉ R

instance : SignSet (Iio (0 : ℝ)) where
  add_mem a ha b hb := by simp only [mem_Iio] at *; linarith
  mul_mem a ha c hc := by simp only [mem_Iio] at *; nlinarith
  add_mem_compl a ha b hb := by simp only [mem_Iio, not_lt] at *; linarith
  mul_mem_compl a ha c hc := by simp only [mem_Iio, not_lt] at *; nlinarith

instance : SignSet (Iic (0 : ℝ)) where
  add_mem a ha b hb := by simp only [mem_Iic] at *; linarith
  mul_mem a ha c hc := by simp only [mem_Iic] at *; nlinarith
  add_mem_compl a ha b hb := by simp only [mem_Iic, not_le] at *; linarith
  mul_mem_compl a ha c hc := by simp only [mem_Iic, not_le] at *; nlinarith

instance : SignSet (Ioi (0 : ℝ)) where
  add_mem a ha b hb := by simp only [mem_Ioi] at *; linarith
  mul_mem a ha c hc := by simp only [mem_Ioi] at *; nlinarith
  add_mem_compl a ha b hb := by simp only [mem_Ioi, not_lt] at *; linarith
  mul_mem_compl a ha c hc := by simp only [mem_Ioi, not_lt] at *; nlinarith

instance : SignSet (Ici (0 : ℝ)) where
  add_mem a ha b hb := by simp only [mem_Ici] at *; linarith
  mul_mem a ha c hc := by simp only [mem_Ici] at *; nlinarith
  add_mem_compl a ha b hb := by simp only [mem_Ici, not_le] at *; linarith
  mul_mem_compl a ha c hc := by simp only [mem_Ici, not_le] at *; nlinarith

namespace SignSet

variable {R : Set ℝ} [SignSet R]

lemma sum_sq_mul_mem_aux {ι : Type*} (P : Set ℝ) (hadd : ∀ a ∈ P, ∀ b ∈ P, a + b ∈ P)
    (hmul : ∀ a ∈ P, ∀ c : ℝ, 0 < c → c * a ∈ P) (s : Finset ι) (b c : ι → ℝ)
    (hb : ∀ i ∈ s, b i ∈ P) (hc : ∃ i ∈ s, c i ≠ 0) :
    ∑ i ∈ s, c i ^ 2 * b i ∈ P := by
  classical
  have key : ∀ t : Finset ι, t.Nonempty → (∀ i ∈ t, b i ∈ P ∧ c i ≠ 0) →
      ∑ i ∈ t, c i ^ 2 * b i ∈ P := by
    intro t ht h
    induction ht using Finset.Nonempty.cons_induction with
    | singleton a =>
      simp only [Finset.mem_singleton, forall_eq] at h
      simpa using hmul _ h.1 _ (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h.2)))
    | cons a t hat ht ih =>
      rw [Finset.sum_cons]
      have ha := h a (Finset.mem_cons_self a t)
      exact hadd _ (hmul _ ha.1 _ (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 ha.2)))) _
        (ih fun i hi => h i (Finset.mem_cons_of_mem hi))
  rw [← Finset.sum_filter_add_sum_filter_not s (fun i => c i ≠ 0)]
  have h0 : ∑ i ∈ s with ¬ c i ≠ 0, c i ^ 2 * b i = 0 :=
    Finset.sum_eq_zero fun i hi => by simp_all
  rw [h0, add_zero]
  obtain ⟨i, hi, hci⟩ := hc
  exact key _ ⟨i, Finset.mem_filter.2 ⟨hi, hci⟩⟩ fun j hj =>
    ⟨hb j (Finset.mem_filter.1 hj).1, (Finset.mem_filter.1 hj).2⟩

lemma sum_sq_mul_mem {ι : Type*} (s : Finset ι) (b c : ι → ℝ) (hb : ∀ i ∈ s, b i ∈ R)
    (hc : ∃ i ∈ s, c i ≠ 0) : ∑ i ∈ s, c i ^ 2 * b i ∈ R :=
  sum_sq_mul_mem_aux R SignSet.add_mem SignSet.mul_mem s b c hb hc

lemma sum_sq_mul_not_mem {ι : Type*} (s : Finset ι) (b c : ι → ℝ) (hb : ∀ i ∈ s, b i ∉ R)
    (hc : ∃ i ∈ s, c i ≠ 0) : ∑ i ∈ s, c i ^ 2 * b i ∉ R :=
  sum_sq_mul_mem_aux Rᶜ SignSet.add_mem_compl SignSet.mul_mem_compl s b c hb hc

end SignSet

variable {E F E' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup E'] [Module ℝ E']

/-- `B` takes values in `R` on the nonzero vectors of `W`. -/
def FormOn (R : Set ℝ) (B : LinearMap.BilinForm ℝ E) (W : Submodule ℝ E) : Prop :=
  ∀ x ∈ W, x ≠ 0 → B x x ∈ R

/-- The `R`-index of `B`: the supremum of the dimensions of finite-dimensional subspaces on
whose nonzero vectors `B` takes values in `R`. -/
noncomputable def formIndex (R : Set ℝ) (B : LinearMap.BilinForm ℝ E) : ℕ∞ :=
  ⨆ W : {W : Submodule ℝ E // FiniteDimensional ℝ W ∧ FormOn R B W}, (finrank ℝ W.1 : ℕ∞)

/-- Number of negative directions. -/
noncomputable abbrev negIndex (B : LinearMap.BilinForm ℝ E) : ℕ∞ := formIndex (Iio 0) B

/-- Number of nonpositive directions. -/
noncomputable abbrev nonposIndex (B : LinearMap.BilinForm ℝ E) : ℕ∞ := formIndex (Iic 0) B

variable {R : Set ℝ} {B : LinearMap.BilinForm ℝ E}

lemma le_formIndex (W : Submodule ℝ E) [FiniteDimensional ℝ W] (hW : FormOn R B W) :
    (finrank ℝ W : ℕ∞) ≤ formIndex R B :=
  le_iSup_of_le (⟨W, ‹_›, hW⟩ : {W : Submodule ℝ E // FiniteDimensional ℝ W ∧ FormOn R B W})
    le_rfl

lemma formIndex_le {k : ℕ∞}
    (h : ∀ W : Submodule ℝ E, FiniteDimensional ℝ W → FormOn R B W → (finrank ℝ W : ℕ∞) ≤ k) :
    formIndex R B ≤ k :=
  iSup_le fun W => h W.1 W.2.1 W.2.2

lemma formOn_bot : FormOn R B ⊥ := fun x hx h0 => absurd ((Submodule.mem_bot ℝ).1 hx) h0

instance : Nonempty {W : Submodule ℝ E // FiniteDimensional ℝ W ∧ FormOn R B W} :=
  ⟨⟨⊥, inferInstance, formOn_bot⟩⟩

/-- Pulling back along an injective linear map can only decrease the index. -/
lemma formIndex_comp_le (f : E' →ₗ[ℝ] E) (hf : Function.Injective f) :
    formIndex R (B.compl₁₂ f f) ≤ formIndex R B := by
  refine formIndex_le fun W hW hBW => ?_
  have hinj : Function.Injective (f.domRestrict W) := by
    intro a b h; exact Subtype.ext (hf (by simpa using h))
  have : finrank ℝ (W.map f) = finrank ℝ W :=
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective f hf W)).symm
  rw [← this]
  refine le_formIndex _ ?_
  rintro _ ⟨y, hy, rfl⟩ hx
  exact hBW y hy (by rintro rfl; simp at hx)

/-- The index is invariant under linear isomorphisms. -/
lemma formIndex_comp_equiv (f : E' ≃ₗ[ℝ] E) :
    formIndex R (B.compl₁₂ f.toLinearMap f.toLinearMap) = formIndex R B := by
  refine le_antisymm (formIndex_comp_le _ f.injective) ?_
  have h := formIndex_comp_le (R := R) (B := B.compl₁₂ f.toLinearMap f.toLinearMap)
    (f.symm : E →ₗ[ℝ] E') f.symm.injective
  convert h using 2
  ext x y; simp

/-- Restriction to a subspace can only decrease the index. -/
lemma formIndex_restrict_le (W : Submodule ℝ E) :
    formIndex R (B.compl₁₂ W.subtype W.subtype) ≤ formIndex R B :=
  formIndex_comp_le _ W.injective_subtype

lemma formIndex_mono {R' : Set ℝ} (h : R ⊆ R') : formIndex R B ≤ formIndex R' B :=
  formIndex_le fun W _ hW => le_formIndex W fun x hx hx0 => h (hW x hx hx0)

/-! ### Finite dimensions: orthogonal bases -/

section Basis

variable {ι : Type*} [Fintype ι] (v : Basis ι ℝ E)

lemma apply_eq_sum_of_isOrthoᵢ (hv : B.IsOrthoᵢ v) (x : E) :
    B x x = ∑ i, v.repr x i ^ 2 * B (v i) (v i) := by
  classical
  conv_lhs => rw [← v.sum_repr x]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · ring
  · intro j _ hj; simp [hv hj, hv hj.symm]
  · simp

lemma repr_eq_zero_of_mem_span {p : ι → Prop} {x : E}
    (hx : x ∈ Submodule.span ℝ (v '' {i | p i})) {i : ι} (hi : ¬ p i) : v.repr x i = 0 := by
  rw [v.mem_span_image] at hx
  by_contra h
  exact hi (hx (Finsupp.mem_support_iff.2 h))

lemma finrank_span_image (p : ι → Prop) [DecidablePred p] :
    finrank ℝ (Submodule.span ℝ (v '' {i | p i})) = (Finset.univ.filter p).card := by
  have hli : LinearIndependent ℝ (fun i : {i // p i} => v i) :=
    v.linearIndependent.comp _ Subtype.val_injective
  have : v '' {i | p i} = Set.range (fun i : {i // p i} => v i) := by
    ext x; simp
  rw [this, finrank_span_eq_card hli, Fintype.card_subtype]

variable [SignSet R]

lemma formOn_span_of_isOrthoᵢ (hv : B.IsOrthoᵢ v) (p : ι → Prop) (hp : ∀ i, p i → B (v i) (v i) ∈ R) :
    FormOn R B (Submodule.span ℝ (v '' {i | p i})) := by
  classical
  intro x hx hx0
  rw [apply_eq_sum_of_isOrthoᵢ v hv, ← Finset.sum_filter_add_sum_filter_not Finset.univ p]
  have h0 : ∑ i ∈ Finset.univ with ¬ p i, v.repr x i ^ 2 * B (v i) (v i) = 0 :=
    Finset.sum_eq_zero fun i hi => by
      rw [repr_eq_zero_of_mem_span v hx (Finset.mem_filter.1 hi).2]; ring
  rw [h0, add_zero]
  refine SignSet.sum_sq_mul_mem _ _ _ (fun i hi => hp i (Finset.mem_filter.1 hi).2) ?_
  by_contra hc
  simp only [not_exists, not_and, not_not] at hc
  apply hx0
  rw [← v.sum_repr x]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : p i
  · rw [hc i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩), zero_smul]
  · rw [repr_eq_zero_of_mem_span v hx hi, zero_smul]

lemma formOn_compl_span_of_isOrthoᵢ (hv : B.IsOrthoᵢ v) (p : ι → Prop)
    (hp : ∀ i, p i → B (v i) (v i) ∉ R) :
    ∀ x ∈ Submodule.span ℝ (v '' {i | p i}), x ≠ 0 → B x x ∉ R := by
  classical
  intro x hx hx0
  rw [apply_eq_sum_of_isOrthoᵢ v hv, ← Finset.sum_filter_add_sum_filter_not Finset.univ p]
  have h0 : ∑ i ∈ Finset.univ with ¬ p i, v.repr x i ^ 2 * B (v i) (v i) = 0 :=
    Finset.sum_eq_zero fun i hi => by
      rw [repr_eq_zero_of_mem_span v hx (Finset.mem_filter.1 hi).2]; ring
  rw [h0, add_zero]
  refine SignSet.sum_sq_mul_not_mem _ _ _ (fun i hi => hp i (Finset.mem_filter.1 hi).2) ?_
  by_contra hc
  simp only [not_exists, not_and, not_not] at hc
  apply hx0
  rw [← v.sum_repr x]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : p i
  · rw [hc i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩), zero_smul]
  · rw [repr_eq_zero_of_mem_span v hx hi, zero_smul]

/-- A subspace on which `B` lies in `R` meets a subspace on which `B` avoids `R` trivially. -/
lemma inf_eq_bot_of_formOn {W P : Submodule ℝ E} (hW : FormOn R B W)
    (hP : ∀ x ∈ P, x ≠ 0 → B x x ∉ R) : W ⊓ P = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  by_contra h0
  exact hP x hx.2 h0 (hW x hx.1 h0)

/-- **Sylvester's law of inertia**: in finite dimensions the `R`-index equals the number of
vectors of an orthogonal basis on which `B` takes values in `R`. -/
theorem formIndex_eq_card_of_isOrthoᵢ [FiniteDimensional ℝ E] (hv : B.IsOrthoᵢ v)
    [DecidablePred fun i => B (v i) (v i) ∈ R] :
    formIndex R B = (Finset.univ.filter fun i => B (v i) (v i) ∈ R).card := by
  classical
  apply le_antisymm
  · refine formIndex_le fun W _ hW => ?_
    set P := Submodule.span ℝ (v '' {i | B (v i) (v i) ∉ R})
    have hP := formOn_compl_span_of_isOrthoᵢ v hv (fun i => B (v i) (v i) ∉ R) (fun i h => h)
    have hinf := inf_eq_bot_of_formOn hW hP
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq W P
    rw [hinf, finrank_bot, add_zero] at h1
    have h2 : finrank ℝ (W ⊔ P : Submodule ℝ E) ≤ Fintype.card ι := by
      rw [← finrank_eq_card_basis v]; exact Submodule.finrank_le _
    have h3 : finrank ℝ P = (Finset.univ.filter fun i => B (v i) (v i) ∉ R).card := by
      convert finrank_span_image v (fun i => B (v i) (v i) ∉ R)
    have h4 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun i => B (v i) (v i) ∈ R)
    rw [Finset.card_univ] at h4
    have : finrank ℝ W ≤ (Finset.univ.filter fun i => B (v i) (v i) ∈ R).card := by omega
    exact_mod_cast this
  · have := le_formIndex (R := R) (B := B) _
      (formOn_span_of_isOrthoᵢ v hv (fun i => B (v i) (v i) ∈ R) fun i h => h)
    rwa [finrank_span_image] at this

end Basis

/-- In finite dimensions a symmetric form has finite index `k`, and there is a complementary
subspace of dimension `finrank E - k` on whose nonzero vectors `B` avoids `R`. -/
theorem exists_compl_formIndex [SignSet R] [FiniteDimensional ℝ E] (hB : B.IsSymm) :
    ∃ k : ℕ, formIndex R B = k ∧ ∃ P : Submodule ℝ E,
      (∀ x ∈ P, x ≠ 0 → B x x ∉ R) ∧ finrank ℝ P + k = finrank ℝ E := by
  classical
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (LinearMap.BilinForm.isSymm_iff.1 hB)
  refine ⟨_, formIndex_eq_card_of_isOrthoᵢ v hv, ?_⟩
  refine ⟨Submodule.span ℝ (v '' {i | B (v i) (v i) ∉ R}),
    formOn_compl_span_of_isOrthoᵢ v hv _ fun i h => h, ?_⟩
  rw [finrank_span_image]
  have h4 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i => B (v i) (v i) ∈ R)
  rw [Finset.card_univ, Fintype.card_fin] at h4
  omega

lemma formIndex_ne_top [SignSet R] [FiniteDimensional ℝ E] (hB : B.IsSymm) :
    formIndex R B ≠ ⊤ := by
  obtain ⟨k, hk, -⟩ := exists_compl_formIndex (R := R) hB
  simp [hk]

lemma formIndex_le_finrank [SignSet R] [FiniteDimensional ℝ E] :
    formIndex R B ≤ finrank ℝ E :=
  formIndex_le fun W _ _ => by exact_mod_cast Submodule.finrank_le W

/-! ### Direct sums -/

/-- The orthogonal direct sum of two forms on `E × F`. -/
def sumForm (S : LinearMap.BilinForm ℝ E) (D : LinearMap.BilinForm ℝ F) :
    LinearMap.BilinForm ℝ (E × F) :=
  S.compl₁₂ (LinearMap.fst ℝ E F) (LinearMap.fst ℝ E F) +
    D.compl₁₂ (LinearMap.snd ℝ E F) (LinearMap.snd ℝ E F)

@[simp] lemma sumForm_apply (S : LinearMap.BilinForm ℝ E) (D : LinearMap.BilinForm ℝ F)
    (x y : E × F) : sumForm S D x y = S x.1 y.1 + D x.2 y.2 := rfl

lemma sumForm_isSymm {S : LinearMap.BilinForm ℝ E} {D : LinearMap.BilinForm ℝ F}
    (hS : S.IsSymm) (hD : D.IsSymm) : (sumForm S D).IsSymm := by
  rw [LinearMap.BilinForm.isSymm_def] at *
  intro x y; simp [hS x.1, hD x.2]

/-- `formIndex R S + formIndex R D ≤ formIndex R (S ⊕ D)`. -/
lemma add_le_formIndex_sumForm [SignSet R] (S : LinearMap.BilinForm ℝ E)
    (D : LinearMap.BilinForm ℝ F) :
    formIndex R S + formIndex R D ≤ formIndex R (sumForm S D) := by
  refine ENat.iSup_add_iSup_le fun W₁ W₂ => ?_
  obtain ⟨W₁, h₁, hS⟩ := W₁
  obtain ⟨W₂, h₂, hD⟩ := W₂
  let f := W₁.subtype.prodMap W₂.subtype
  have hf : Function.Injective f := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [f, LinearMap.prodMap_apply, Submodule.coe_subtype, Prod.mk.injEq] at h
    ext <;> simp [h.1, h.2]
  have hrank : finrank ℝ (LinearMap.range f) = finrank ℝ W₁ + finrank ℝ W₂ := by
    rw [LinearMap.finrank_range_of_inj hf, Module.finrank_prod]
  have := le_formIndex (R := R) (B := sumForm S D) (LinearMap.range f) ?_
  · rw [hrank] at this; exact_mod_cast this
  rintro _ ⟨⟨a, b⟩, rfl⟩ h0
  simp only [f, LinearMap.prodMap_apply, Submodule.coe_subtype, sumForm_apply]
  by_cases ha : (a : E) = 0
  · have hb : (b : F) ≠ 0 := by
      intro hb; apply h0; simp [f, ha, hb]
    simp only [ha, map_zero, LinearMap.zero_apply, zero_add]
    exact hD _ b.2 hb
  by_cases hb : (b : F) = 0
  · simp only [hb, map_zero, LinearMap.zero_apply, add_zero]
    exact hS _ a.2 ha
  exact SignSet.add_mem _ (hS _ a.2 ha) _ (hD _ b.2 hb)

/-- Finite-dimensional upper bound for direct sums. -/
lemma formIndex_sumForm_le_of_finiteDimensional [SignSet R] [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] {S : LinearMap.BilinForm ℝ E} {D : LinearMap.BilinForm ℝ F}
    (hS : S.IsSymm) (hD : D.IsSymm) :
    formIndex R (sumForm S D) ≤ formIndex R S + formIndex R D := by
  obtain ⟨k, hk, P, hP, hPk⟩ := exists_compl_formIndex (R := R) hS
  obtain ⟨l, hl, Q, hQ, hQl⟩ := exists_compl_formIndex (R := R) hD
  rw [hk, hl]
  refine formIndex_le fun W _ hW => ?_
  have hPQ : ∀ x ∈ P.prod Q, x ≠ 0 → sumForm S D x x ∉ R := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩ h0
    simp only [sumForm_apply]
    by_cases ha0 : a = 0
    · have hb0 : b ≠ 0 := by rintro rfl; exact h0 (by simp [ha0])
      simp only [ha0, map_zero, LinearMap.zero_apply, zero_add]; exact hQ b hb hb0
    by_cases hb0 : b = 0
    · simp only [hb0, map_zero, LinearMap.zero_apply, add_zero]; exact hP a ha ha0
    exact SignSet.add_mem_compl _ (hP a ha ha0) _ (hQ b hb hb0)
  have hinf := inf_eq_bot_of_formOn hW hPQ
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq W (P.prod Q)
  rw [hinf, finrank_bot, add_zero] at h1
  have h2 : finrank ℝ (W ⊔ P.prod Q : Submodule ℝ (E × F)) ≤ finrank ℝ E + finrank ℝ F := by
    rw [← Module.finrank_prod]; exact Submodule.finrank_le _
  have h3 : finrank ℝ (P.prod Q) = finrank ℝ P + finrank ℝ Q := by
    rw [LinearEquiv.finrank_eq (Submodule.prodEquiv P Q), Module.finrank_prod]
  have : finrank ℝ W ≤ k + l := by omega
  exact_mod_cast this

lemma isSymm_compl₁₂ {B : LinearMap.BilinForm ℝ E} (hB : B.IsSymm) (f : E' →ₗ[ℝ] E) :
    LinearMap.BilinForm.IsSymm (B.compl₁₂ f f) := by
  rw [LinearMap.BilinForm.isSymm_def] at *
  intro x y; simp [hB (f x)]

/-- **Additivity of the index for orthogonal direct sums**, in any dimension. -/
theorem formIndex_sumForm [SignSet R] {S : LinearMap.BilinForm ℝ E}
    {D : LinearMap.BilinForm ℝ F} (hS : S.IsSymm) (hD : D.IsSymm) :
    formIndex R (sumForm S D) = formIndex R S + formIndex R D := by
  refine le_antisymm ?_ (add_le_formIndex_sumForm S D)
  refine formIndex_le fun W _ hW => ?_
  set U := W.map (LinearMap.fst ℝ E F)
  set V := W.map (LinearMap.snd ℝ E F)
  let h := U.subtype.prodMap V.subtype
  have hinj : Function.Injective h := by
    rintro ⟨a, b⟩ ⟨c, d⟩ hh
    simp only [h, LinearMap.prodMap_apply, Submodule.coe_subtype, Prod.mk.injEq] at hh
    ext <;> simp [hh.1, hh.2]
  have hrange : W ≤ LinearMap.range h := by
    intro w hw
    exact ⟨(⟨w.1, ⟨w, hw, rfl⟩⟩, ⟨w.2, ⟨w, hw, rfl⟩⟩), rfl⟩
  set W' := W.comap h
  have hmap : W'.map h = W := Submodule.map_comap_eq_of_le hrange
  have hrank : finrank ℝ W' = finrank ℝ W := by
    rw [← hmap]; exact LinearEquiv.finrank_eq (Submodule.equivMapOfInjective h hinj W')
  have hform : (sumForm S D).compl₁₂ h h =
      sumForm (S.compl₁₂ U.subtype U.subtype) (D.compl₁₂ V.subtype V.subtype) := by
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    simp [h, sumForm]
  have hW' : FormOn R (sumForm (S.compl₁₂ U.subtype U.subtype) (D.compl₁₂ V.subtype V.subtype))
      W' := by
    intro x hx hx0
    rw [← hform]
    exact hW (h x) hx (fun h0 => hx0 (hinj (by rw [h0, map_zero])))
  have h1 := le_formIndex W' hW'
  have h2 := formIndex_sumForm_le_of_finiteDimensional (R := R)
    (isSymm_compl₁₂ hS U.subtype) (isSymm_compl₁₂ hD V.subtype)
  have h3 := add_le_add (formIndex_restrict_le (R := R) (B := S) U)
    (formIndex_restrict_le (R := R) (B := D) V)
  rw [← hrank]
  exact h1.trans (h2.trans h3)

/-- If `B ∘ Ψ = S ⊕ D` for a linear isomorphism `Ψ`, the index of `B` is the sum. -/
lemma formIndex_eq_add_of_equiv [SignSet R] {G : Type*} [AddCommGroup G] [Module ℝ G]
    {B : LinearMap.BilinForm ℝ G} (Ψ : (E × F) ≃ₗ[ℝ] G) {S : LinearMap.BilinForm ℝ E}
    {D : LinearMap.BilinForm ℝ F} (hS : S.IsSymm) (hD : D.IsSymm)
    (h : B.compl₁₂ Ψ.toLinearMap Ψ.toLinearMap = sumForm S D) :
    formIndex R B = formIndex R S + formIndex R D := by
  rw [← formIndex_sumForm hS hD, ← h, formIndex_comp_equiv]

/-- The graph map `x ↦ (x, J x)`. -/
def liftGraph (J : E →ₗ[ℝ] F) : E →ₗ[ℝ] E × F := LinearMap.id.prod J

@[simp] lemma liftGraph_apply (J : E →ₗ[ℝ] F) (x : E) : liftGraph J x = (x, J x) := rfl

/-- The shear `(x, z) ↦ (x, J x + z)`. -/
def liftShear (J : E →ₗ[ℝ] F) : (E × F) ≃ₗ[ℝ] (E × F) where
  toFun p := (p.1, J p.1 + p.2)
  invFun p := (p.1, p.2 - J p.1)
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, map_add, Prod.mk_add_mk]; abel_nf
  map_smul' c p := by simp
  left_inv p := by simp
  right_inv p := by simp

/-- **Schur complement inertia (Haynsworth)** for a symmetric form on `E × F`.
If `J : E → F` is a stationary lift, i.e. `B (x, J x) (0, z) = 0` for all `x, z`, then
`index B = index (Schur complement) + index (F-block)`, where the Schur complement is
`x ↦ B (x, J x) (x, J x)`. No dimension or invertibility assumptions are needed. -/
theorem formIndex_eq_of_stationary_lift [SignSet R] {B : LinearMap.BilinForm ℝ (E × F)}
    (hB : B.IsSymm) (J : E →ₗ[ℝ] F) (hJ : ∀ x z, B (x, J x) (0, z) = 0) :
    formIndex R B = formIndex R (B.compl₁₂ (liftGraph J) (liftGraph J)) +
      formIndex R (B.compl₁₂ (LinearMap.inr ℝ E F) (LinearMap.inr ℝ E F)) := by
  refine formIndex_eq_add_of_equiv (liftShear J) (isSymm_compl₁₂ hB _) (isSymm_compl₁₂ hB _) ?_
  have hsymm := LinearMap.BilinForm.isSymm_def.1 hB
  refine LinearMap.ext fun p => LinearMap.ext fun q => ?_
  have hp : liftShear J p = (p.1, J p.1) + (0, p.2) := by simp [liftShear]
  have hq : liftShear J q = (q.1, J q.1) + (0, q.2) := by simp [liftShear]
  simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, sumForm_apply, liftGraph_apply,
    LinearMap.coe_inr]
  rw [hp, hq, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hJ,
    hsymm (0, p.2), hJ]
  ring

/-- The graph map `z ↦ (K z, z)`. -/
def liftGraph' (K : F →ₗ[ℝ] E) : F →ₗ[ℝ] E × F := K.prod LinearMap.id

@[simp] lemma liftGraph'_apply (K : F →ₗ[ℝ] E) (z : F) : liftGraph' K z = (K z, z) := rfl

/-- The shear `(z, x) ↦ (x + K z, z)`. -/
def liftShear' (K : F →ₗ[ℝ] E) : (F × E) ≃ₗ[ℝ] (E × F) where
  toFun p := (p.2 + K p.1, p.1)
  invFun p := (p.2, p.1 - K p.2)
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, map_add, Prod.mk_add_mk]; abel_nf
  map_smul' c p := by simp
  left_inv p := by simp
  right_inv p := by simp

/-- **Schur complement inertia**, eliminating the first factor: if `K : F → E` is a stationary
lift, `B (K z, z) (x, 0) = 0` for all `x, z`, then
`index B = index (z ↦ B (K z, z) (K z, z)) + index (E-block)`. -/
theorem formIndex_eq_of_stationary_lift' [SignSet R] {B : LinearMap.BilinForm ℝ (E × F)}
    (hB : B.IsSymm) (K : F →ₗ[ℝ] E) (hK : ∀ x z, B (K z, z) (x, 0) = 0) :
    formIndex R B = formIndex R (B.compl₁₂ (liftGraph' K) (liftGraph' K)) +
      formIndex R (B.compl₁₂ (LinearMap.inl ℝ E F) (LinearMap.inl ℝ E F)) := by
  refine formIndex_eq_add_of_equiv (liftShear' K) (isSymm_compl₁₂ hB _) (isSymm_compl₁₂ hB _) ?_
  have hsymm := LinearMap.BilinForm.isSymm_def.1 hB
  refine LinearMap.ext fun p => LinearMap.ext fun q => ?_
  have hp : liftShear' K p = (K p.1, p.1) + (p.2, 0) := by simp [liftShear', add_comm]
  have hq : liftShear' K q = (K q.1, q.1) + (q.2, 0) := by simp [liftShear', add_comm]
  simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, sumForm_apply, liftGraph'_apply,
    LinearMap.coe_inl]
  rw [hp, hq, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hK,
    hsymm (p.2, 0), hK]
  ring

end LTFixedRank
