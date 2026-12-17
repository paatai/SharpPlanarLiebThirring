import LTSmallExp.Basic.Defs
import LTFixedRank.Optimizer.Existence.Dichotomy.IMS
import LTFixedRank.Spectral.BSBackground

/-!
# Counting functions

* `N_V(u)` is antitone in `u ≥ 0`, and vanishes when `V = 0` a.e.;
* complementary nonnegative subspaces: for a finite-dimensional space `F` of test functions there
  is a subspace `P ≤ F` with `dim F ≤ dim P + N_V(u)` on which `q_V + u² ‖·‖² ≥ 0`. Indeed,
  diagonalize the (symmetric) form on `F`: the span of the diagonal directions on which it is
  negative is a space of test functions on which it is negative definite, so its dimension is at
  most `N_V(u)`, and the span of the other directions is `P`;
* layer cake for potentials: `M_∞(X) = ∫_0^∞ N_X(k) d(k^r)` for every potential `X`, including
  `X = 0` a.e., where both sides vanish.
-/

open MeasureTheory Module
open scoped ENNReal

noncomputable section

namespace LTSmallExp

open LTFixedRank (negCount energyBil)

/-- `N_V(u') ≤ N_V(u)` for `0 ≤ u ≤ u'`. -/
theorem negCount_anti (V : Plane → ℝ) {u u' : ℝ} (hu : 0 ≤ u) (huu : u ≤ u') :
    negCount V u' ≤ negCount V u := by
  unfold negCount
  refine iSup_mono fun F => iSup_mono fun hF => iSup_mono fun hfin => ?_
  refine iSup_le fun h => le_iSup_of_le (fun f hf hf0 => ?_) le_rfl
  have h1 := h f hf hf0
  have h2 : u ^ 2 * LTFixedRank.massSq f ≤ u' ^ 2 * LTFixedRank.massSq f :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu huu 2) (LTFixedRank.massSq_nonneg f)
  linarith

/-- `N_V(u) = 0` if `V = 0` a.e.: the form is then nonnegative. -/
theorem negCount_eq_zero_of_ae {V : Plane → ℝ} (h0 : V =ᵐ[volume] 0) (u : ℝ) :
    negCount V u = 0 := by
  refine le_antisymm ?_ bot_le
  unfold negCount
  refine iSup_le fun F => iSup_le fun hF => iSup_le fun hfin => iSup_le fun hneg => ?_
  have hbot : F = ⊥ := by
    refine (Submodule.eq_bot_iff F).2 fun f hf => ?_
    by_contra hf0
    have h1 := hneg f hf hf0
    have h2 : ∫ x, V x * f x ^ 2 = 0 :=
      integral_eq_zero_of_ae (h0.mono fun x hx => by simp [hx])
    have h3 : 0 ≤ ∫ x, ‖fderiv ℝ f x‖ ^ 2 := integral_nonneg fun x => sq_nonneg _
    have h4 : 0 ≤ u ^ 2 * LTFixedRank.massSq f :=
      mul_nonneg (sq_nonneg u) (LTFixedRank.massSq_nonneg f)
    rw [LTFixedRank.energy, h2] at h1
    linarith
  subst hbot
  simp

/-! ### Complementary nonnegative subspaces -/

/-- The form `q_V + u² ‖·‖²` on a space `F` of test functions. -/
def formOn {F : Submodule ℝ (LTFixedRank.Plane → ℝ)} (hF : F ≤ LTFixedRank.testFunctions) {V : LTFixedRank.Plane → ℝ}
    (hV : LocallyIntegrable V) (u : ℝ) : LinearMap.BilinForm ℝ F :=
  (energyBil (fun x => V x - u ^ 2) (hV.sub (locallyIntegrable_const _))).compl₁₂
    (Submodule.inclusion hF) (Submodule.inclusion hF)

theorem formOn_self {F : Submodule ℝ (LTFixedRank.Plane → ℝ)} (hF : F ≤ LTFixedRank.testFunctions)
    {V : LTFixedRank.Plane → ℝ} (hV : LocallyIntegrable V) (u : ℝ) (f : F) :
    formOn hF hV u f f = LTFixedRank.energy V f + u ^ 2 * LTFixedRank.massSq f := by
  rw [formOn, LinearMap.compl₁₂_apply, LTFixedRank.energyBil_self]
  exact LTFixedRank.energy_sub_const hV (hF f.2) (u ^ 2)

theorem formOn_isSymm {F : Submodule ℝ (LTFixedRank.Plane → ℝ)} (hF : F ≤ LTFixedRank.testFunctions)
    {V : LTFixedRank.Plane → ℝ} (hV : LocallyIntegrable V) (u : ℝ) : LinearMap.IsSymm (formOn hF hV u) := by
  refine ⟨fun f g => ?_⟩
  simp only [formOn, LinearMap.compl₁₂_apply, RingHom.id_apply]
  exact (LTFixedRank.energyBil_isSymm _ _).eq _ _

/-- A bilinear form in an orthogonal basis is a weighted sum of squares. -/
theorem bilin_eq_sum_sq {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (Φ : LinearMap.BilinForm ℝ E) (v : Basis (Fin n) ℝ E) (hv : Φ.IsOrthoᵢ v) (f : E) :
    Φ f f = ∑ i, v.repr f i ^ 2 * Φ (v i) (v i) := by
  conv_lhs => rw [← v.sum_repr f]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · ring
  · intro j _ hji
    rw [hv hji]
    ring
  · simp

/-- For a finite-dimensional space `F` of test functions there is `P ≤ F` with
`dim F ≤ dim P + N_V(u)` on which `q_V + u² ‖·‖² ≥ 0`. -/
theorem exists_nonneg_subspace {V : LTFixedRank.Plane → ℝ} (hV : LocallyIntegrable V) (u : ℝ)
    {F : Submodule ℝ (LTFixedRank.Plane → ℝ)} (hF : F ≤ LTFixedRank.testFunctions) [FiniteDimensional ℝ F] :
    ∃ P : Submodule ℝ F, (finrank ℝ F : ℕ∞) ≤ finrank ℝ P + negCount V u ∧
      ∀ f ∈ P, 0 ≤ LTFixedRank.energy V (f : LTFixedRank.Plane → ℝ) +
        u ^ 2 * LTFixedRank.massSq (f : LTFixedRank.Plane → ℝ) := by
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis (formOn_isSymm hF hV u)
  set Φ := formOn hF hV u with hΦ
  let S : Set (Fin (finrank ℝ F)) := {i | Φ (v i) (v i) < 0}
  let P : Submodule ℝ F := Submodule.span ℝ (v '' Sᶜ)
  let N : Submodule ℝ F := Submodule.span ℝ (v '' S)
  have hdiag := bilin_eq_sum_sq Φ v hv
  have hP : ∀ f ∈ P, 0 ≤ Φ f f := by
    intro f hf
    rw [v.mem_span_image] at hf
    rw [hdiag]
    refine Finset.sum_nonneg fun i _ => ?_
    by_cases hi : i ∈ S
    · have : v.repr f i = 0 := by
        by_contra h
        exact hf (Finsupp.mem_support_iff.2 h) hi
      simp [this]
    · exact mul_nonneg (sq_nonneg _) (not_lt.1 hi)
  have hN : ∀ f ∈ N, f ≠ 0 → Φ f f < 0 := by
    intro f hf hf0
    rw [v.mem_span_image] at hf
    obtain ⟨i, hi⟩ : ∃ i, v.repr f i ≠ 0 := by
      by_contra h
      push Not at h
      exact hf0 (v.repr.injective (by ext i; simp [h i]))
    have hiS : i ∈ S := hf (Finsupp.mem_support_iff.2 hi)
    rw [hdiag]
    have hle : ∀ j ∈ Finset.univ, v.repr f j ^ 2 * Φ (v j) (v j) ≤ 0 := by
      intro j _
      by_cases hj : j ∈ S
      · exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (le_of_lt hj)
      · have : v.repr f j = 0 := by
          by_contra h
          exact hj (hf (Finsupp.mem_support_iff.2 h))
        simp [this]
    calc ∑ j, v.repr f j ^ 2 * Φ (v j) (v j) < ∑ _j : Fin (finrank ℝ F), (0 : ℝ) :=
          Finset.sum_lt_sum hle ⟨i, Finset.mem_univ _,
            mul_neg_of_pos_of_neg (by positivity) hiS⟩
      _ = 0 := by simp
  have hsup : N ⊔ P = ⊤ := by
    rw [← Submodule.span_union, ← Set.image_union, Set.union_compl_self, Set.image_univ,
      v.span_eq]
  have hdim : finrank ℝ F ≤ finrank ℝ N + finrank ℝ P := by
    have := Submodule.finrank_add_le_finrank_add_finrank N P
    rwa [hsup, finrank_top] at this
  have hNcount : (finrank ℝ N : ℕ∞) ≤ negCount V u := by
    set N' : Submodule ℝ (LTFixedRank.Plane → ℝ) := N.map F.subtype
    have hN'F : N' ≤ LTFixedRank.testFunctions := (Submodule.map_subtype_le F N).trans hF
    have hrank : finrank ℝ N' = finrank ℝ N := Submodule.finrank_map_subtype_eq F N
    have hneg : ∀ g ∈ N', g ≠ 0 → LTFixedRank.energy V g + u ^ 2 * LTFixedRank.massSq g < 0 := by
      intro g hg hg0
      obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.1 hg
      have hf0 : f ≠ 0 := by
        rintro rfl
        exact hg0 (map_zero _)
      have := hN f hf hf0
      rwa [hΦ, formOn_self] at this
    rw [← hrank]
    unfold negCount
    exact le_iSup_of_le N' (le_iSup_of_le hN'F (le_iSup_of_le inferInstance
      (le_iSup_of_le hneg le_rfl)))
  refine ⟨P, ?_, fun f hf => ?_⟩
  · calc (finrank ℝ F : ℕ∞) ≤ (finrank ℝ N : ℕ∞) + finrank ℝ P := by exact_mod_cast hdim
      _ ≤ negCount V u + finrank ℝ P := by gcongr
      _ = finrank ℝ P + negCount V u := add_comm _ _
  · have := hP f hf
    rwa [hΦ, formOn_self] at this

/-! ### Layer cake for potentials -/

/-- `M_∞(X) = ∫_0^∞ N_X(k) d(k^r)` for every potential `X`. -/
theorem momentSum_top_eq_lintegral {γ : ℝ} (hγ : 0 < γ) {X : Plane → ℝ} (hX : IsPot γ X) :
    momentSum ⊤ γ X = ∫⁻ k in Set.Ioi (0 : ℝ), (negCount X k : ℝ≥0∞) *
      ENNReal.ofReal (LTFixedRank.Exps.r γ * k ^ (LTFixedRank.Exps.r γ - 1)) := by
  by_cases h0 : X =ᵐ[volume] 0
  · have hL : momentSum ⊤ γ X = 0 := by
      unfold momentSum
      refine tsum_eq_zero_iff.2 fun j => ?_
      split_ifs with hj
      · have : kSq X j = 0 := LTFixedRank.kSq_eq_zero_of_ae h0 hj.1
        rw [this, ENNReal.zero_rpow_of_pos hγ]
      · rfl
    rw [hL]
    simp [negCount_eq_zero_of_ae h0]
  · rw [momentSum_eq_lintegral_capCount hγ (hX.admissible h0) ⊤]
    simp only [capCount, min_eq_right le_top]

/-- `k ↦ N_X(k)` is a.e.-measurable on `(0, ∞)`. -/
theorem aemeasurable_negCount (X : Plane → ℝ) :
    AEMeasurable (fun k => (negCount X k : ℝ≥0∞)) (volume.restrict (Set.Ioi (0 : ℝ))) :=
  aemeasurable_restrict_of_antitoneOn measurableSet_Ioi fun _ ha _ _ hab =>
    ENat.toENNReal_le.2 (negCount_anti X (le_of_lt ha) hab)

end LTSmallExp
