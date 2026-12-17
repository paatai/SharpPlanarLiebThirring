import LTFixedRank.Matrix.SchurComplement
import LTFixedRank.Spectral.AbstractInertia
import LTSmallExp.Comparison.TraceExp.Defs

/-!
# Inertia of the band form: reduction to the matrix of the trace expansion

(paper, line 214, "a loss of `m` dimensions in the count up to momentum one costs at most `m`";
lines 216–222, source coordinates; lines 1531–1575, one restriction per fast site and
(realform); lines 1615–1657, the embedding and (sch).)

All forms are real: on the real axis the band form and the matrices of the trace expansion are
real symmetric. For a bilinear form `B` on a real vector space, `formIndex (Ici 0) B` is the
number of nonnegative directions of `B` (the largest dimension of a subspace on whose nonzero
vectors `B x x ≥ 0`), `formIndex (Ioi 0) B` the number of positive directions, and
`nonposIndex B`, `negIndex B` the numbers of nonpositive and negative directions. Only the
values `B x x` matter (`formIndex_congr`); no symmetry of `B` is assumed unless stated.

* (I1) `formIndex_le_of_le_comp`: if `B x x ≤ B' (T x) (T x)` and `T` kills no nonzero vector at
  which `B` is nonnegative, every nonnegative subspace of `B` maps injectively onto a
  nonnegative subspace of `B'` (lines 1639–1640, "the map to `(c, v)` is injective on positive
  spaces"). Special cases: `formIndex_Ici_le_of_injective`, `formIndex_Ioi_le_of_injective`;
  along a map with finite-dimensional kernel at most its dimension is lost
  (`formIndex_le_of_le_comp_add_finrank_ker`).
* (I2) `formIndex_le_comp_add_finrank`, with the cases `formIndex_le_restrict_ker_add_finrank`,
  `formIndex_le_restrict_add_finrank_quotient`, `formIndex_le_comp_add_finrank_quotient_range`
  and `formIndex_le_add_finrank_of_eqOn_ker`: a restriction to a subspace of codimension `m`
  loses at most `m` directions (line 1535, "losing at most one dimension per fast site";
  lines 1619–1620, a column set to zero at cost one in the index).
* `formIndex_eq_of_stationary_lift_of_notMem`: fibre directions which are never counted do not
  count (lines 219–220, "minimizing penalties for a given sum gives the original form, with
  strictly negative extra directions").
* `nonposIndex_eq_negIndex`, `formIndex_Ici_eq_formIndex_Ioi`: for a symmetric form with trivial
  radical the nonpositive and the negative (the nonnegative and the positive) directions are
  equally many; `nonposIndex_opForm_eq_negIndex` for an invertible symmetric operator.
* (I3) `formIndex_block_eq`, `formIndex_Ici_block_eq`, `formIndex_Ioi_block_eq`: completing the
  square in the field (Haynsworth; lines 1640–1641). For
  `B((c, v), (c, v)) = M(c, c) + 2⟪Sc, v⟫ − ⟪Av, v⟫` with `A` symmetric and invertible,
  `n_≥(B) = n_−(A) + n_≥(M + ⟪A⁻¹S·, S·⟫)`, and the same with positive directions. The
  inequality "≤" of the reduction is an equality.
* (I4) `formIndex_Ioi_toBilin'_eq_posIdx`, `formIndex_Ici_toBilin'_eq_posIdx`: the positive
  (for an invertible matrix also the nonnegative) directions of a real symmetric matrix are its
  `posIdx`. Versions for Hermitian complex matrices with real entries:
  `formIndex_Ioi_toBilin'_re_eq_posIdx`, `formIndex_Ici_toBilin'_re_eq_posIdx`; for
  `D(x) + H` at a real point (`markDiag_ofReal`): `formIndex_Ioi_toBilin'_markDiag_add`,
  `formIndex_Ici_toBilin'_markDiag_add` (`H` real symmetric) and
  `formIndex_Ioi_toBilin'_markDiag_add_re`, `formIndex_Ici_toBilin'_markDiag_add_re` (`H`
  Hermitian with real entries).
-/

open Module Set Matrix LTFixedRank
open scoped RealInnerProductSpace Pointwise

noncomputable section

namespace LTSmallExp.Comparison

section General

variable {E F G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G]

/-- An injective map from a finite-dimensional space along which `B` takes values in `R` at the
nonzero vectors bounds the `R`-index from below. -/
theorem le_formIndex_of_injective {R : Set ℝ} {B : LinearMap.BilinForm ℝ E} {U : Type*}
    [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U] (φ : U →ₗ[ℝ] E)
    (hφ : Function.Injective φ) (h : ∀ x, x ≠ 0 → B (φ x) (φ x) ∈ R) :
    (finrank ℝ U : ℕ∞) ≤ formIndex R B := by
  rw [← LinearMap.finrank_range_of_inj hφ]
  refine le_formIndex _ ?_
  rintro _ ⟨x, rfl⟩ hx
  exact h x fun h0 => hx (by rw [h0, map_zero])

/-- **(I1) Comparison of forms along a map** (paper, lines 1568–1574 and 1632–1640). Let `R` be
upward closed, e.g. `Ici 0` or `Ioi 0`. If `B x x ≤ B' (T x) (T x)` for all `x`, and `T x ≠ 0`
whenever `x ≠ 0` and `B x x ∈ R` (so that every subspace on which `B` takes values in `R` maps
injectively to one on which `B'` does), then `formIndex R B ≤ formIndex R B'`. -/
theorem formIndex_le_of_le_comp {R : Set ℝ} (hR : ∀ a ∈ R, ∀ b, a ≤ b → b ∈ R)
    {B : LinearMap.BilinForm ℝ E} {B' : LinearMap.BilinForm ℝ F} (T : E →ₗ[ℝ] F)
    (hT : ∀ x, x ≠ 0 → B x x ∈ R → T x ≠ 0) (hle : ∀ x, B x x ≤ B' (T x) (T x)) :
    formIndex R B ≤ formIndex R B' := by
  refine formIndex_le fun W _ hW => ?_
  have hinj : Function.Injective (T.domRestrict W) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    by_contra h0
    have hx0 : (x : E) ≠ 0 := fun h => h0 (Subtype.ext h)
    exact hT x hx0 (hW x x.2 hx0) (LinearMap.mem_ker.1 hx)
  refine le_formIndex_of_injective (T.domRestrict W) hinj fun x hx => ?_
  have hx0 : (x : E) ≠ 0 := fun h => hx (Subtype.ext h)
  exact hR _ (hW x x.2 hx0) _ (hle x)

/-- (I1) for the nonnegative directions and an injective map. -/
theorem formIndex_Ici_le_of_injective {B : LinearMap.BilinForm ℝ E}
    {B' : LinearMap.BilinForm ℝ F} (T : E →ₗ[ℝ] F) (hT : Function.Injective T)
    (hle : ∀ x, B x x ≤ B' (T x) (T x)) : formIndex (Ici 0) B ≤ formIndex (Ici 0) B' :=
  formIndex_le_of_le_comp (fun _ ha _ hab => Set.mem_Ici.2 (le_trans (Set.mem_Ici.1 ha) hab)) T
    (fun _ hx _ h => hx (hT (by rw [h, map_zero]))) hle

/-- (I1) for the positive directions and an injective map. -/
theorem formIndex_Ioi_le_of_injective {B : LinearMap.BilinForm ℝ E}
    {B' : LinearMap.BilinForm ℝ F} (T : E →ₗ[ℝ] F) (hT : Function.Injective T)
    (hle : ∀ x, B x x ≤ B' (T x) (T x)) : formIndex (Ioi 0) B ≤ formIndex (Ioi 0) B' :=
  formIndex_le_of_le_comp
    (fun _ ha _ hab => Set.mem_Ioi.2 (lt_of_lt_of_le (Set.mem_Ioi.1 ha) hab)) T
    (fun _ hx _ h => hx (hT (by rw [h, map_zero]))) hle

/-- (I1) along a map with finite-dimensional kernel: at most `dim ker T` directions are lost. -/
theorem formIndex_le_of_le_comp_add_finrank_ker {R : Set ℝ}
    (hR : ∀ a ∈ R, ∀ b, a ≤ b → b ∈ R) {B : LinearMap.BilinForm ℝ E}
    {B' : LinearMap.BilinForm ℝ F} (T : E →ₗ[ℝ] F) [FiniteDimensional ℝ (LinearMap.ker T)]
    (hle : ∀ x, B x x ≤ B' (T x) (T x)) :
    formIndex R B ≤ formIndex R B' + finrank ℝ (LinearMap.ker T) := by
  refine formIndex_le fun U _ hU => ?_
  set TU := T ∘ₗ U.subtype
  let ψ : LinearMap.ker TU →ₗ[ℝ] LinearMap.ker T :=
    LinearMap.codRestrict (LinearMap.ker T) (U.subtype ∘ₗ (LinearMap.ker TU).subtype)
      fun x => LinearMap.mem_ker.2 (LinearMap.mem_ker.1 x.2)
  have hψ : Function.Injective ψ := by
    intro x y hxy
    have h := congrArg (fun z : LinearMap.ker T => (z : E)) hxy
    exact Subtype.ext (Subtype.ext h)
  have h1 := LinearMap.finrank_range_add_finrank_ker TU
  have h2 := LinearMap.finrank_le_finrank_of_injective hψ
  have h3 : (finrank ℝ (LinearMap.range TU) : ℕ∞) ≤ formIndex R B' := by
    refine le_formIndex _ ?_
    rintro _ ⟨x, rfl⟩ hx
    have hx0 : (x : E) ≠ 0 := fun h => hx (by simp [TU, h])
    exact hR _ (hU x x.2 hx0) _ (hle x)
  calc (finrank ℝ U : ℕ∞) = finrank ℝ (LinearMap.range TU) + finrank ℝ (LinearMap.ker TU) := by
        rw [← h1]; push_cast; ring
    _ ≤ formIndex R B' + finrank ℝ (LinearMap.ker T) := add_le_add h3 (by exact_mod_cast h2)

/-- **(I2) Finite codimension** (paper, line 1535: restricting to the minimizing graph loses at
most one dimension per fast site; lines 1619–1620: a column set to zero costs one). If the kernel
of a map `L` to a finite-dimensional space lies in the range of `T`, then
`formIndex R B ≤ formIndex R (B ∘ T) + dim G`. -/
theorem formIndex_le_comp_add_finrank {R : Set ℝ} (B : LinearMap.BilinForm ℝ E) (T : F →ₗ[ℝ] E)
    (L : E →ₗ[ℝ] G) [FiniteDimensional ℝ G] (hL : LinearMap.ker L ≤ LinearMap.range T) :
    formIndex R B ≤ formIndex R (B.compl₁₂ T T) + finrank ℝ G := by
  refine formIndex_le fun U _ hU => ?_
  have h1 : finrank ℝ U ≤ finrank ℝ (LinearMap.ker (L ∘ₗ U.subtype)) + finrank ℝ G := by
    have h := LinearMap.finrank_range_add_finrank_ker (L ∘ₗ U.subtype)
    have h' := Submodule.finrank_le (LinearMap.range (L ∘ₗ U.subtype))
    omega
  set K := LinearMap.ker (L ∘ₗ U.subtype)
  let g : K →ₗ[ℝ] LinearMap.range T :=
    LinearMap.codRestrict (LinearMap.range T) (U.subtype ∘ₗ K.subtype)
      fun x => hL (LinearMap.mem_ker.2 (LinearMap.mem_ker.1 x.2))
  obtain ⟨φ, hφ⟩ := Module.projective_lifting_property T.rangeRestrict g
    (LinearMap.surjective_rangeRestrict T)
  have hTφ : ∀ x, T (φ x) = ((x : U) : E) := fun x => by
    have h := congrArg (fun f : K →ₗ[ℝ] LinearMap.range T => ((f x : LinearMap.range T) : E)) hφ
    simpa [g] using h
  have hinj : Function.Injective φ := by
    intro x y hxy
    have h := congrArg T hxy
    rw [hTφ, hTφ] at h
    exact Subtype.ext (Subtype.ext h)
  have h3 := le_formIndex_of_injective (R := R) (B := B.compl₁₂ T T) φ hinj fun x hx => by
    rw [LinearMap.compl₁₂_apply, hTφ]
    exact hU _ (x : U).2 fun h => hx (Subtype.ext (Subtype.ext h))
  calc (finrank ℝ U : ℕ∞) ≤ finrank ℝ K + finrank ℝ G := by exact_mod_cast h1
    _ ≤ formIndex R (B.compl₁₂ T T) + finrank ℝ G := add_le_add h3 le_rfl

/-- (I2) Restriction to the kernel of a map to a finite-dimensional space. -/
theorem formIndex_le_restrict_ker_add_finrank {R : Set ℝ} (B : LinearMap.BilinForm ℝ E)
    (L : E →ₗ[ℝ] G) [FiniteDimensional ℝ G] :
    formIndex R B ≤ formIndex R (B.compl₁₂ (LinearMap.ker L).subtype (LinearMap.ker L).subtype) +
      finrank ℝ G :=
  formIndex_le_comp_add_finrank B _ L (by rw [Submodule.range_subtype])

/-- (I2) Restriction to a subspace of finite codimension. -/
theorem formIndex_le_restrict_add_finrank_quotient {R : Set ℝ} (B : LinearMap.BilinForm ℝ E)
    (W : Submodule ℝ E) [FiniteDimensional ℝ (E ⧸ W)] :
    formIndex R B ≤ formIndex R (B.compl₁₂ W.subtype W.subtype) + finrank ℝ (E ⧸ W) :=
  formIndex_le_comp_add_finrank B W.subtype W.mkQ
    (by rw [Submodule.ker_mkQ, Submodule.range_subtype])

/-- (I2) Composition with a map whose range has finite codimension. -/
theorem formIndex_le_comp_add_finrank_quotient_range {R : Set ℝ} (B : LinearMap.BilinForm ℝ E)
    (T : F →ₗ[ℝ] E) [FiniteDimensional ℝ (E ⧸ LinearMap.range T)] :
    formIndex R B ≤ formIndex R (B.compl₁₂ T T) + finrank ℝ (E ⧸ LinearMap.range T) :=
  formIndex_le_comp_add_finrank B T (LinearMap.range T).mkQ (by rw [Submodule.ker_mkQ])

/-- (I2) with a change of the form on the kernel (paper, lines 1619–1620: first restrict the
scalar of a column to zero, then restore the internal matrix). -/
theorem formIndex_le_add_finrank_of_eqOn_ker {R : Set ℝ} {B B' : LinearMap.BilinForm ℝ E}
    (L : E →ₗ[ℝ] G) [FiniteDimensional ℝ G] (h : ∀ x ∈ LinearMap.ker L, B x x = B' x x) :
    formIndex R B ≤ formIndex R B' + finrank ℝ G := by
  refine (formIndex_le_restrict_ker_add_finrank B L).trans (add_le_add ?_ le_rfl)
  rw [formIndex_congr (B' := B'.compl₁₂ (LinearMap.ker L).subtype (LinearMap.ker L).subtype)
    fun x => h x x.2]
  exact formIndex_restrict_le _

/-- **Uncounted fibre directions** (paper, lines 219–220: minimizing the penalties for a given
sum gives the original form, with strictly negative extra directions). If `J : E → F` is a
stationary lift for a symmetric form `B` on `E × F` and `B` takes no value in `R` at the nonzero
vectors of the fibre `0 × F`, then `formIndex R B = formIndex R (B ∘ (id, J))`. -/
theorem formIndex_eq_of_stationary_lift_of_notMem {R : Set ℝ} [SignSet R]
    {B : LinearMap.BilinForm ℝ (E × F)} (hB : B.IsSymm) (J : E →ₗ[ℝ] F)
    (hJ : ∀ x z, B (x, J x) (0, z) = 0) (hF : ∀ z, z ≠ 0 → B (0, z) (0, z) ∉ R) :
    formIndex R B = formIndex R (B.compl₁₂ (liftGraph J) (liftGraph J)) := by
  rw [formIndex_eq_of_stationary_lift hB J hJ]
  have h0 : formIndex R (B.compl₁₂ (LinearMap.inr ℝ E F) (LinearMap.inr ℝ E F)) = 0 := by
    refine le_antisymm (formIndex_le fun W _ hW => ?_) bot_le
    have : W = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro z hz
      by_contra h0
      exact hF z h0 (hW z hz h0)
    subst this
    simp
  rw [h0, add_zero]

/-- `formIndex R (−B) = formIndex (−R) B`. -/
theorem formIndex_neg (R : Set ℝ) (B : LinearMap.BilinForm ℝ E) :
    formIndex R (-B) = formIndex (-R) B := by
  have h : FormOn R (-B) = FormOn (-R) B := by
    funext W
    simp only [FormOn, LinearMap.neg_apply, Set.mem_neg]
  unfold formIndex
  rw [h]

/-- **Nondegenerate forms** (used in the field block of (sch), lines 1640–1641). For a symmetric
form with trivial radical, the nonpositive directions are no more than the negative ones:
`n_≤(B) = n_<(B)`. If `W` is a maximal negative subspace, `B ≥ 0` on its `B`-orthogonal `K`, and
`E = W + K`; a null vector of `B` in `K` is then in the radical. -/
theorem nonposIndex_eq_negIndex {B : LinearMap.BilinForm ℝ E} (hB : B.IsSymm)
    (hB0 : ∀ x, (∀ y, B x y = 0) → x = 0) : nonposIndex B = negIndex B := by
  refine le_antisymm ?_ (formIndex_mono Iio_subset_Iic_self)
  rcases eq_or_ne (negIndex B) ⊤ with htop | htop
  · rw [htop]; exact le_top
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 htop
  have hn' : formIndex (Iio 0) B = n := hn.symm
  have hsymm := LinearMap.BilinForm.isSymm_def.1 hB
  obtain ⟨W, hWn, hWd, hW⟩ := (le_formIndex_iff (R := Iio 0) (B := B) n).1 hn'.ge
  set φ : E →ₗ[ℝ] Module.Dual ℝ W := B.compl₂ W.subtype
  have hK : ∀ x, x ∈ LinearMap.ker φ ↔ ∀ w ∈ W, B x w = 0 := by
    intro x
    rw [LinearMap.mem_ker]
    constructor
    · intro h w hw
      simpa [φ] using LinearMap.congr_fun h ⟨w, hw⟩
    · intro h
      ext w
      simpa [φ] using h w w.2
  have hpos : ∀ x ∈ LinearMap.ker φ, 0 ≤ B x x := by
    intro x hx
    by_contra hneg
    push Not at hneg
    have hxK := (hK x).1 hx
    have hxW : x ∉ W := fun h => by
      have := hxK x h
      linarith
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hneg
    have hW'n : finrank ℝ (W ⊔ Submodule.span ℝ {x} : Submodule ℝ E) = n + 1 := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span ℝ {x})
      have h2 : W ⊓ Submodule.span ℝ {x} = ⊥ := by
        rw [Submodule.eq_bot_iff]
        rintro y ⟨hyW, hyx⟩
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hyx
        by_contra h0
        have hc : c ≠ 0 := by rintro rfl; simp at h0
        exact hxW (by simpa [hc] using W.smul_mem c⁻¹ hyW)
      rw [h2, finrank_bot, add_zero, finrank_span_singleton hx0, hWn] at h1
      exact h1
    have hW' : FormOn (Iio 0) B (W ⊔ Submodule.span ℝ {x}) := by
      intro y hy hy0
      obtain ⟨w, hw, z, hz, rfl⟩ := Submodule.mem_sup.1 hy
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
      have hxw : B x w = 0 := hxK w hw
      have hwx : B w x = 0 := by rw [hsymm]; exact hxw
      have hexp : B (w + c • x) (w + c • x) = B w w + c ^ 2 * B x x := by
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          hxw, hwx]
        ring
      rw [mem_Iio, hexp]
      by_cases hw0 : w = 0
      · subst hw0
        have hc : c ≠ 0 := by rintro rfl; simp at hy0
        have hc2 : 0 < c ^ 2 := by positivity
        simp only [map_zero, zero_add]
        exact mul_neg_of_pos_of_neg hc2 hneg
      · have h1 : B w w < 0 := Set.mem_Iio.1 (hW w hw hw0)
        have h2 : c ^ 2 * B x x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) hneg.le
        linarith
    have := le_formIndex _ hW'
    rw [hW'n, hn'] at this
    norm_cast at this
    omega
  have hdec : ∀ x, ∃ w ∈ W, x - w ∈ LinearMap.ker φ := by
    intro x
    have hinj : Function.Injective (φ ∘ₗ W.subtype) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro w hw
      by_contra h0
      have hw0 : (w : E) ≠ 0 := fun h => h0 (Subtype.ext h)
      have h1 : B w w = 0 := by
        simpa [φ] using LinearMap.congr_fun (LinearMap.mem_ker.1 hw) w
      have h2 : B w w < 0 := Set.mem_Iio.1 (hW w w.2 hw0)
      linarith
    have hdim : finrank ℝ W = finrank ℝ (Module.Dual ℝ W) :=
      (Subspace.dual_finrank_eq (K := ℝ) (V := W)).symm
    obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj (φ x)
    refine ⟨w, w.2, ?_⟩
    rw [LinearMap.mem_ker, map_sub, ← hw]
    simp
  refine formIndex_le fun V _ hV => ?_
  rw [← hn]
  by_contra hlt
  push Not at hlt
  have hlt' : n < finrank ℝ V := by exact_mod_cast hlt
  have hker : LinearMap.ker (φ ∘ₗ V.subtype) ≠ ⊥ := by
    intro hbot
    have h1 := LinearMap.finrank_range_add_finrank_ker (φ ∘ₗ V.subtype)
    rw [hbot, finrank_bot, add_zero] at h1
    have h2 := Submodule.finrank_le (LinearMap.range (φ ∘ₗ V.subtype))
    rw [Subspace.dual_finrank_eq (K := ℝ) (V := W), hWn] at h2
    omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hvK : (v : E) ∈ LinearMap.ker φ := LinearMap.mem_ker.2 (LinearMap.mem_ker.1 hv)
  have hv0' : (v : E) ≠ 0 := fun h => hv0 (Subtype.ext h)
  have hvv : B v v = 0 := le_antisymm (Set.mem_Iic.1 (hV v v.2 hv0')) (hpos v hvK)
  have hvKy : ∀ y ∈ LinearMap.ker φ, B v y = 0 := by
    intro y hy
    have hq : ∀ t : ℝ, 0 ≤ B y y * (t * t) + 2 * B v y * t + 0 := by
      intro t
      have h := hpos (v + t • y) (Submodule.add_mem _ hvK (Submodule.smul_mem _ t hy))
      have hexp : B (v + t • y) (v + t • y) = B y y * (t * t) + 2 * B v y * t := by
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hvv]
        rw [hsymm y v]
        ring
      linarith
    have hd := discrim_le_zero hq
    rw [discrim] at hd
    nlinarith [sq_nonneg (B v y)]
  have hvW : ∀ w ∈ W, B v w = 0 := (hK v).1 hvK
  apply hv0'
  refine hB0 _ fun x => ?_
  obtain ⟨w, hw, hxw⟩ := hdec x
  have hx : x = w + (x - w) := by abel
  rw [hx, map_add, hvW w hw, hvKy _ hxw, add_zero]

/-- For a symmetric form with trivial radical, the nonnegative directions are no more than the
positive ones. -/
theorem formIndex_Ici_eq_formIndex_Ioi {B : LinearMap.BilinForm ℝ E} (hB : B.IsSymm)
    (hB0 : ∀ x, (∀ y, B x y = 0) → x = 0) : formIndex (Ici 0) B = formIndex (Ioi 0) B := by
  have hB' : (-B).IsSymm := by
    rw [LinearMap.BilinForm.isSymm_def] at hB ⊢
    intro x y
    simp [hB x y]
  have hB0' : ∀ x, (∀ y, (-B) x y = 0) → x = 0 := fun x h => hB0 x fun y => by simpa using h y
  have h : formIndex (Iic 0) (-B) = formIndex (Iio 0) (-B) := nonposIndex_eq_negIndex hB' hB0'
  rwa [formIndex_neg, formIndex_neg, Set.neg_Iic, Set.neg_Iio, neg_zero] at h

end General

section Block

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F]

/-- The form `x, y ↦ ⟪A x, y⟫` of a symmetric operator is symmetric. -/
theorem opForm_isSymm {A : F →L[ℝ] F} (hA : A.IsSymmetric) : (opForm A).IsSymm := by
  refine LinearMap.BilinForm.isSymm_def.2 fun x y => ?_
  have h := hA x y
  simp only [ContinuousLinearMap.coe_coe] at h
  rw [opForm_apply, opForm_apply, h, real_inner_comm]

/-- The form of an invertible operator has trivial radical. -/
theorem opForm_eq_zero {A : F →L[ℝ] F} (hAu : IsUnit A) {x : F} (hx : ∀ y, opForm A x y = 0) :
    x = 0 := by
  have h1 : A x = 0 := inner_self_eq_zero.1 (hx (A x))
  calc x = (Ring.inverse A * A) x := by rw [Ring.inverse_mul_cancel A hAu, one_apply_eq_self]
    _ = 0 := by rw [mul_apply_eq_comp, h1, map_zero]

/-- For a symmetric invertible operator, `n_≤(A) = n_<(A)`. -/
theorem nonposIndex_opForm_eq_negIndex {A : F →L[ℝ] F} (hA : A.IsSymmetric) (hAu : IsUnit A) :
    nonposIndex (opForm A) = negIndex (opForm A) :=
  nonposIndex_eq_negIndex (opForm_isSymm hA) fun _ hx => opForm_eq_zero hAu hx

/-- The symmetric block form on `E × F` with `E`-block the symmetrization of `M`, coupling `S`
and `F`-block `−A`: `(c, v), (c', v') ↦ (M(c, c') + M(c', c))/2 + ⟪Sc, v'⟫ + ⟪v, Sc'⟫ − ⟪Av, v'⟫`. -/
def fieldBlockForm (M : LinearMap.BilinForm ℝ E) (S : E →ₗ[ℝ] F) (A : F →L[ℝ] F) :
    LinearMap.BilinForm ℝ (E × F) :=
  LinearMap.mk₂ ℝ
    (fun p q => (M p.1 q.1 + M q.1 p.1) / 2 + ⟪S p.1, q.2⟫ + ⟪p.2, S q.1⟫ - ⟪A p.2, q.2⟫)
    (fun p p' q => by
      simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply, inner_add_left]
      ring)
    (fun c p q => by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul,
        real_inner_smul_left]
      ring)
    (fun p q q' => by
      simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply, inner_add_right]
      ring)
    (fun c p q => by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul,
        real_inner_smul_right]
      ring)

@[simp] theorem fieldBlockForm_apply (M : LinearMap.BilinForm ℝ E) (S : E →ₗ[ℝ] F)
    (A : F →L[ℝ] F) (p q : E × F) :
    fieldBlockForm M S A p q =
      (M p.1 q.1 + M q.1 p.1) / 2 + ⟪S p.1, q.2⟫ + ⟪p.2, S q.1⟫ - ⟪A p.2, q.2⟫ := rfl

theorem fieldBlockForm_isSymm (M : LinearMap.BilinForm ℝ E) (S : E →ₗ[ℝ] F) {A : F →L[ℝ] F}
    (hA : A.IsSymmetric) : (fieldBlockForm M S A).IsSymm := by
  refine LinearMap.BilinForm.isSymm_def.2 fun p q => ?_
  have h := hA p.2 q.2
  simp only [ContinuousLinearMap.coe_coe] at h
  rw [fieldBlockForm_apply, fieldBlockForm_apply, h, real_inner_comm (A q.2) p.2,
    real_inner_comm (S p.1) q.2, real_inner_comm p.2 (S q.1)]
  ring

/-- **(I3) Completing the square in the field** (Haynsworth; paper, lines 1640–1641). Let `A` be
a symmetric invertible operator on a real inner product space `F`, `S : E → F` linear and `B` a
bilinear form on `E × F` with `B((c, v), (c, v)) = M(c, c) + 2⟪Sc, v⟫ − ⟪Av, v⟫`. Then, for
every `R` as in `SignSet`, the stationary lift `v = A⁻¹Sc` splits the index:
`formIndex R B = formIndex R (M + ⟪A⁻¹S·, S·⟫) + formIndex R (−⟪A·, ·⟫)`. -/
theorem formIndex_block_eq {R : Set ℝ} [SignSet R] {M : LinearMap.BilinForm ℝ E}
    {S : E →ₗ[ℝ] F} {A : F →L[ℝ] F} (hA : A.IsSymmetric) (hAu : IsUnit A)
    {B : LinearMap.BilinForm ℝ (E × F)}
    (hB : ∀ c v, B (c, v) (c, v) = M c c + 2 * ⟪S c, v⟫ - ⟪A v, v⟫) :
    formIndex R B = formIndex R (M + (opForm (Ring.inverse A)).compl₁₂ S S) +
      formIndex R (-opForm A) := by
  set Ai := Ring.inverse A
  have hAi : ∀ v, A (Ai v) = v := fun v => by
    rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel A hAu, one_apply_eq_self]
  set J : E →ₗ[ℝ] F := (Ai : F →ₗ[ℝ] F) ∘ₗ S
  have hJ : ∀ x, J x = Ai (S x) := fun _ => rfl
  have h0 : formIndex R B = formIndex R (fieldBlockForm M S A) := formIndex_congr fun p => by
    obtain ⟨c, v⟩ := p
    rw [hB, fieldBlockForm_apply, real_inner_comm (S c) v]
    ring
  have hstat : ∀ x z, fieldBlockForm M S A (x, J x) (0, z) = 0 := by
    intro x z
    simp only [fieldBlockForm_apply, map_zero, LinearMap.zero_apply, inner_zero_right, hJ, hAi]
    ring
  rw [h0, formIndex_eq_of_stationary_lift (fieldBlockForm_isSymm M S hA) J hstat]
  congr 1
  · refine formIndex_congr fun x => ?_
    simp only [LinearMap.compl₁₂_apply, liftGraph_apply, fieldBlockForm_apply, hJ, hAi,
      LinearMap.add_apply, opForm_apply]
    ring
  · refine formIndex_congr fun z => ?_
    simp

/-- **(I3) for the nonnegative directions**: the nonnegative directions of the field block are
the negative directions of `A`, so `n_≥(B) = n_−(A) + n_≥(M + ⟪A⁻¹S·, S·⟫)`. -/
theorem formIndex_Ici_block_eq {M : LinearMap.BilinForm ℝ E} {S : E →ₗ[ℝ] F} {A : F →L[ℝ] F}
    (hA : A.IsSymmetric) (hAu : IsUnit A) {B : LinearMap.BilinForm ℝ (E × F)}
    (hB : ∀ c v, B (c, v) (c, v) = M c c + 2 * ⟪S c, v⟫ - ⟪A v, v⟫) :
    formIndex (Ici 0) B =
      negIndex (opForm A) + formIndex (Ici 0) (M + (opForm (Ring.inverse A)).compl₁₂ S S) := by
  have h : formIndex (Iic 0) (opForm A) = negIndex (opForm A) :=
    nonposIndex_opForm_eq_negIndex hA hAu
  rw [formIndex_block_eq hA hAu hB, formIndex_neg, Set.neg_Ici, neg_zero, h]
  exact add_comm _ _

/-- **(I3) for the positive directions**: `n_+(B) = n_−(A) + n_+(M + ⟪A⁻¹S·, S·⟫)`. -/
theorem formIndex_Ioi_block_eq {M : LinearMap.BilinForm ℝ E} {S : E →ₗ[ℝ] F} {A : F →L[ℝ] F}
    (hA : A.IsSymmetric) (hAu : IsUnit A) {B : LinearMap.BilinForm ℝ (E × F)}
    (hB : ∀ c v, B (c, v) (c, v) = M c c + 2 * ⟪S c, v⟫ - ⟪A v, v⟫) :
    formIndex (Ioi 0) B =
      negIndex (opForm A) + formIndex (Ioi 0) (M + (opForm (Ring.inverse A)).compl₁₂ S S) := by
  rw [formIndex_block_eq hA hAu hB, formIndex_neg, Set.neg_Ioi, neg_zero]
  exact add_comm _ _

end Block

section Matrix

variable {n : Type*}

theorem isHermitian_map_ofReal {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    (A.map ((↑) : ℝ → ℂ)).IsHermitian :=
  hA.map _ fun x => by simp

theorem isHermitian_map_re {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (A.map Complex.re).IsHermitian :=
  hA.map _ fun z => by simp

/-- A complex matrix with real entries is the complexification of its real part. -/
theorem map_re_map_ofReal {A : Matrix n n ℂ} (hre : ∀ i j, (A i j).im = 0) :
    (A.map Complex.re).map ((↑) : ℝ → ℂ) = A := by
  ext i j
  simp [Complex.ext_iff, hre i j]

variable [Fintype n] [DecidableEq n]

/-- A real symmetric matrix and its complexification have the same eigenvalues, with
multiplicity. -/
theorem map_eigenvalues_map_ofReal {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (hAc : (A.map ((↑) : ℝ → ℂ)).IsHermitian) :
    Finset.univ.val.map hAc.eigenvalues = Finset.univ.val.map hA.eigenvalues := by
  have hroots : ∀ f : n → ℂ,
      (∏ i, (Polynomial.X - Polynomial.C (f i))).roots = Finset.univ.val.map f := by
    intro f
    rw [Finset.prod_eq_multiset_prod]
    have : Multiset.map (fun i => Polynomial.X - Polynomial.C (f i)) Finset.univ.val =
        Multiset.map (fun a => Polynomial.X - Polynomial.C a) (Finset.univ.val.map f) := by
      rw [Multiset.map_map]
      rfl
    rw [this, Polynomial.roots_multiset_prod_X_sub_C]
  have h : (A.map ((↑) : ℝ → ℂ)).charpoly =
      ∏ i, (Polynomial.X - Polynomial.C ((hA.eigenvalues i : ℝ) : ℂ)) := by
    rw [show A.map ((↑) : ℝ → ℂ) = A.map Complex.ofRealHom from rfl, Matrix.charpoly_map,
      hA.charpoly_eq, Polynomial.map_prod]
    simp
  rw [hAc.charpoly_eq] at h
  have h2 := congrArg Polynomial.roots h
  rw [hroots, hroots] at h2
  apply Multiset.map_injective Complex.ofReal_injective
  rw [Multiset.map_map, Multiset.map_map]
  exact h2

/-- A real symmetric matrix and its complexification have the same number of eigenvalues with
any given property. -/
theorem card_filter_eigenvalues_map_ofReal {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (hAc : (A.map ((↑) : ℝ → ℂ)).IsHermitian) (p : ℝ → Prop) [DecidablePred p] :
    (Finset.univ.filter fun i => p (hAc.eigenvalues i)).card =
      (Finset.univ.filter fun i => p (hA.eigenvalues i)).card := by
  have key : ∀ f : n → ℝ, (Finset.univ.filter fun i => p (f i)).card =
      Multiset.card (Multiset.filter p (Finset.univ.val.map f)) := by
    intro f
    rw [Multiset.filter_map, Multiset.card_map, ← Finset.filter_val]
    rfl
  rw [key, key, map_eigenvalues_map_ofReal hA hAc]

theorem det_ne_zero_of_map_ofReal {A : Matrix n n ℝ} (h : (A.map ((↑) : ℝ → ℂ)).det ≠ 0) :
    A.det ≠ 0 := fun h0 => h <| by
  have := RingHom.map_det Complex.ofRealHom A
  rw [h0, map_zero] at this
  exact this.symm

variable {N : ℕ}

/-- **(I4) The positive directions of a real symmetric matrix** are counted by `n_+` of the
trace expansion: `formIndex (Ioi 0) (vᵀAv) = posIdx A`. -/
theorem formIndex_Ioi_toBilin'_eq_posIdx {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) :
    formIndex (Ioi 0) (Matrix.toBilin' A) = posIdx (A.map ((↑) : ℝ → ℂ)) := by
  have hAc := isHermitian_map_ofReal hA
  rw [formIndex_toBilin' hA, posIdx, dite_eq_left hAc,
    card_filter_eigenvalues_map_ofReal hA hAc (fun t => 0 < t)]
  unfold eigCount
  norm_cast

/-- **(I4) The nonnegative directions of an invertible real symmetric matrix** are counted by
`n_+` of the trace expansion. -/
theorem formIndex_Ici_toBilin'_eq_posIdx {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    (hdet : A.det ≠ 0) :
    formIndex (Ici 0) (Matrix.toBilin' A) = posIdx (A.map ((↑) : ℝ → ℂ)) := by
  rw [← formIndex_Ioi_toBilin'_eq_posIdx hA, formIndex_toBilin' hA, formIndex_toBilin' hA]
  have h0 : ∀ i, hA.eigenvalues i ≠ 0 := by
    intro i h
    apply hdet
    rw [hA.det_eq_prod_eigenvalues]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h])
  unfold eigCount
  norm_cast
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Ici, Set.mem_Ioi]
  exact ⟨fun h => lt_of_le_of_ne h (h0 i).symm, le_of_lt⟩

/-- (I4) for a Hermitian complex matrix with real entries. -/
theorem formIndex_Ioi_toBilin'_re_eq_posIdx {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (hre : ∀ i j, (A i j).im = 0) :
    formIndex (Ioi 0) (Matrix.toBilin' (A.map Complex.re)) = posIdx A := by
  rw [formIndex_Ioi_toBilin'_eq_posIdx (isHermitian_map_re hA), map_re_map_ofReal hre]

/-- (I4) for an invertible Hermitian complex matrix with real entries. -/
theorem formIndex_Ici_toBilin'_re_eq_posIdx {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (hre : ∀ i j, (A i j).im = 0) (hdet : A.det ≠ 0) :
    formIndex (Ici 0) (Matrix.toBilin' (A.map Complex.re)) = posIdx A := by
  have hdet' : (A.map Complex.re).det ≠ 0 :=
    det_ne_zero_of_map_ofReal (by rwa [map_re_map_ofReal hre])
  rw [formIndex_Ici_toBilin'_eq_posIdx (isHermitian_map_re hA) hdet', map_re_map_ofReal hre]

/-- At a real point `D(x) = diag(z_i − x)` is the complexification of a real diagonal matrix. -/
theorem markDiag_ofReal (zm : Fin N → ℝ) (x : ℝ) :
    markDiag zm x = (diagonal fun i => zm i - x).map ((↑) : ℝ → ℂ) := by
  rw [diagonal_map (by simp)]
  simp [markDiag]

/-- (I4) for `D(x) + H` at a real point `x`, `H` real symmetric (paper, line 1562 and (sch)):
the positive directions of `diag(z_i − x) + H` are `n_+(D(x) + H)`. -/
theorem formIndex_Ioi_toBilin'_markDiag_add {zm : Fin N → ℝ} {x : ℝ}
    {H : Matrix (Fin N) (Fin N) ℝ} (hH : H.IsHermitian) :
    formIndex (Ioi 0) (Matrix.toBilin' (diagonal (fun i => zm i - x) + H)) =
      posIdx (markDiag zm x + H.map ((↑) : ℝ → ℂ)) := by
  rw [formIndex_Ioi_toBilin'_eq_posIdx ((isHermitian_diagonal _).add hH), markDiag_ofReal,
    Matrix.map_add _ Complex.ofReal_add]

/-- (I4) for `D(x) + H` at a real point `x` off the spectrum, `H` real symmetric: the
nonnegative directions of `diag(z_i − x) + H` are `n_+(D(x) + H)`. -/
theorem formIndex_Ici_toBilin'_markDiag_add {zm : Fin N → ℝ} {x : ℝ}
    {H : Matrix (Fin N) (Fin N) ℝ} (hH : H.IsHermitian)
    (hdet : (markDiag zm x + H.map ((↑) : ℝ → ℂ)).det ≠ 0) :
    formIndex (Ici 0) (Matrix.toBilin' (diagonal (fun i => zm i - x) + H)) =
      posIdx (markDiag zm x + H.map ((↑) : ℝ → ℂ)) := by
  rw [markDiag_ofReal, ← Matrix.map_add _ Complex.ofReal_add] at hdet ⊢
  exact formIndex_Ici_toBilin'_eq_posIdx ((isHermitian_diagonal _).add hH)
    (det_ne_zero_of_map_ofReal hdet)

/-- (I4) for `D(x) + H` at a real point `x`, `H` Hermitian with real entries. -/
theorem formIndex_Ioi_toBilin'_markDiag_add_re {zm : Fin N → ℝ} {x : ℝ}
    {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) (hre : ∀ i j, (H i j).im = 0) :
    formIndex (Ioi 0) (Matrix.toBilin' (diagonal (fun i => zm i - x) + H.map Complex.re)) =
      posIdx (markDiag zm x + H) := by
  conv_rhs => rw [← map_re_map_ofReal hre]
  exact formIndex_Ioi_toBilin'_markDiag_add (isHermitian_map_re hH)

/-- (I4) for `D(x) + H` at a real point `x` off the spectrum, `H` Hermitian with real
entries. -/
theorem formIndex_Ici_toBilin'_markDiag_add_re {zm : Fin N → ℝ} {x : ℝ}
    {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) (hre : ∀ i j, (H i j).im = 0)
    (hdet : (markDiag zm x + H).det ≠ 0) :
    formIndex (Ici 0) (Matrix.toBilin' (diagonal (fun i => zm i - x) + H.map Complex.re)) =
      posIdx (markDiag zm x + H) := by
  rw [← map_re_map_ofReal hre] at hdet
  conv_rhs => rw [← map_re_map_ofReal hre]
  exact formIndex_Ici_toBilin'_markDiag_add (isHermitian_map_re hH) hdet

end Matrix

end LTSmallExp.Comparison
