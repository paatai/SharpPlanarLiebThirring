import LTSmallExp.Local.Matrix.Defs
import LTSmallExp.Local.Matrix.StripIndex
import LTSmallExp.Comparison.Inertia

/-!
# Haynsworth inertia for the Schur form (`local-matrix.md` §6)

Let `T` be a bounded symmetric operator on `L²`, `w_i` charges and `ζ_j` dual inputs,
`⟪w_i, ζ_j⟫ = δ_ij`, `𝒩` the inputs neutral on all charges, `P` the projection onto `𝒩` and
`‖P T P‖ < 1`. The form `⟪(T - 1) u, u⟫` is negative definite on `𝒩`, so its positive
directions are counted by the Schur complement against `𝒩`: with `A = T - 1` and
`D = 1 - P T P`,
`2g S_ij = ⟪ζ_i, A ζ_j⟫ + ⟪ζ_i, A D⁻¹ P A ζ_j⟫`.
For a symmetric penalty `Q` on the charges this gives
`posDim (T - penalty g Q w) ⊤ = n₊(S - Q)`, and on the inputs neutral on the charges in `J`,
when `Q` lives on `J × J`, the count is `n₊(S_{Jᶜ})`.
-/

open Module Set LTFixedRank
open scoped RealInnerProductSpace

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (L2)

namespace Haynsworth

/-! ### Positive directions -/

/-- Positive multiples of a form have the same positive directions. -/
theorem formIndex_Ioi_eq_of_mul {E : Type*} [AddCommGroup E] [Module ℝ E]
    {B B' : LinearMap.BilinForm ℝ E} {c : ℝ} (hc : 0 < c) (h : ∀ x, B x x = c * B' x x) :
    formIndex (Ioi 0) B = formIndex (Ioi 0) B' := by
  have hF : FormOn (Ioi 0) B = FormOn (Ioi 0) B' := by
    funext W
    simp only [FormOn, h, mem_Ioi, mul_pos_iff_of_pos_left hc]
  unfold formIndex
  rw [hF]

/-- The positive dimension of `T` on `W` is the number of positive directions of
`u ↦ ⟪T u, u⟫ - ‖u‖²` pulled back along an injective map onto `W`. -/
theorem posDim_eq_formIndex {V : Type*} [AddCommGroup V] [Module ℝ V] (T : L2 →L[ℝ] L2)
    (Φ : V →ₗ[ℝ] L2) (hΦ : Function.Injective Φ) {W : Submodule ℝ L2}
    (hW : LinearMap.range Φ = W) :
    posDim T W = formIndex (Ioi 0) ((opForm (T - 1)).compl₁₂ Φ Φ) := by
  have key : ∀ v, (opForm (T - 1)).compl₁₂ Φ Φ v v = ⟪T (Φ v), Φ v⟫ - ‖Φ v‖ ^ 2 := by
    intro v
    rw [LinearMap.compl₁₂_apply, opForm_apply, _root_.sub_apply, one_apply_eq_self,
      inner_sub_left, real_inner_self_eq_norm_sq]
  apply le_antisymm
  · unfold posDim
    refine iSup_le fun E => iSup_le fun hEW => iSup_le fun hE => ?_
    by_cases hfin : FiniteDimensional ℝ E
    swap
    · rw [Module.finrank_of_not_finite hfin, Nat.cast_zero]
      exact zero_le
    have hER : E ≤ LinearMap.range Φ := hW ▸ hEW
    have hmap : (E.comap Φ).map Φ = E := Submodule.map_comap_eq_of_le hER
    have : FiniteDimensional ℝ ((E.comap Φ).map Φ) := by
      rw [hmap]
      exact hfin
    have : FiniteDimensional ℝ (E.comap Φ) :=
      LinearEquiv.finiteDimensional (Submodule.equivMapOfInjective Φ hΦ (E.comap Φ)).symm
    have hrank : finrank ℝ (E.comap Φ) = finrank ℝ ((E.comap Φ).map Φ) :=
      LinearEquiv.finrank_eq (Submodule.equivMapOfInjective Φ hΦ (E.comap Φ))
    rw [hmap] at hrank
    rw [← hrank]
    refine le_formIndex (E.comap Φ) fun v hv hv0 => ?_
    have hΦv0 : Φ v ≠ 0 := fun h => hv0 (hΦ (h.trans (map_zero Φ).symm))
    have h1 := hE (Φ v) hv hΦv0
    rw [mem_Ioi, key]
    linarith
  · refine formIndex_le fun V' _ hV' => ?_
    have hle : V'.map Φ ≤ W := hW ▸ LinearMap.map_le_range
    rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective Φ hΦ V')]
    unfold posDim
    refine le_iSup_of_le (V'.map Φ) (le_iSup_of_le hle (le_iSup_of_le ?_ le_rfl))
    rintro _ ⟨v, hv, rfl⟩ hu0
    have hv0 : v ≠ 0 := by
      rintro rfl
      exact hu0 (map_zero Φ)
    have h1 := hV' v hv hv0
    rw [mem_Ioi, key] at h1
    linarith

/-! ### The neutral block -/

section Neutral

variable {N : Submodule ℝ L2} [N.HasOrthogonalProjection]

theorem inner_eq_zero_of_starProjection_eq_zero {v z : L2} (hv : N.starProjection v = 0)
    (hz : z ∈ N) : ⟪v, z⟫ = 0 := by
  rw [← Submodule.starProjection_eq_self_iff.2 hz, ← N.inner_starProjection_left_eq_right, hv,
    inner_zero_left]

/-- `‖P T P‖ < 1` makes `⟪(T - 1) z, z⟫ ≤ 0` on the range of `P`. -/
theorem inner_sub_one_nonpos {T : L2 →L[ℝ] L2}
    (hN : ‖N.starProjection ∘L T ∘L N.starProjection‖ < 1) {z : L2} (hz : z ∈ N) :
    ⟪(T - 1) z, z⟫ ≤ 0 := by
  have hself : N.starProjection z = z := Submodule.starProjection_eq_self_iff.2 hz
  have h1 : ⟪T z, z⟫ = ⟪(N.starProjection ∘L T ∘L N.starProjection) z, z⟫ := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hself,
      N.inner_starProjection_left_eq_right, hself]
  have h2 : ⟪(N.starProjection ∘L T ∘L N.starProjection) z, z⟫ ≤ ‖z‖ ^ 2 := by
    calc _ ≤ ‖(N.starProjection ∘L T ∘L N.starProjection) z‖ * ‖z‖ := real_inner_le_norm _ _
      _ ≤ ‖N.starProjection ∘L T ∘L N.starProjection‖ * ‖z‖ * ‖z‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ 1 * ‖z‖ * ‖z‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN.le (norm_nonneg _))
            (norm_nonneg _)
      _ = ‖z‖ ^ 2 := by ring
  rw [_root_.sub_apply, one_apply_eq_self, inner_sub_left, real_inner_self_eq_norm_sq, h1]
  linarith

/-- The stationary lift: `n = D⁻¹ P (T - 1) u`, `D = 1 - P T P`, lies in the range of `P`
and `P (T - 1) (u + n) = 0`. -/
theorem lift_spec {T : L2 →L[ℝ] L2} (hN : ‖N.starProjection ∘L T ∘L N.starProjection‖ < 1)
    (u : L2) :
    Ring.inverse (1 - N.starProjection ∘L T ∘L N.starProjection)
        (N.starProjection ((T - 1) u)) ∈ N ∧
      N.starProjection ((T - 1) (u + Ring.inverse (1 - N.starProjection ∘L T ∘L
        N.starProjection) (N.starProjection ((T - 1) u)))) = 0 := by
  set Pn : L2 →L[ℝ] L2 := N.starProjection with hPn
  set D : L2 →L[ℝ] L2 := 1 - Pn ∘L T ∘L Pn with hD
  have hPn_self : ∀ v ∈ N, Pn v = v := fun v hv => Submodule.starProjection_eq_self_iff.2 hv
  set n := Ring.inverse D (Pn ((T - 1) u)) with hn
  have h1 : D n = Pn ((T - 1) u) := by
    rw [hn, ← mul_apply_eq_comp, Ring.mul_inverse_cancel D (isUnit_one_sub_of_norm_lt_one hN),
      one_apply_eq_self]
  have hDv : D n = n - Pn (T (Pn n)) := rfl
  have hnN : n ∈ N := by
    rw [hDv] at h1
    rw [sub_eq_iff_eq_add.1 h1]
    exact N.add_mem (N.starProjection_apply_mem _) (N.starProjection_apply_mem _)
  refine ⟨hnN, ?_⟩
  rw [hDv, hPn_self _ hnN] at h1
  have h2 : Pn ((T - 1) n) = Pn (T n) - n := by
    rw [_root_.sub_apply, one_apply_eq_self, map_sub, hPn_self _ hnN]
  rw [map_add, map_add, h2, ← h1]
  abel

end Neutral

/-- If `⟪A (u + n), n⟫ = 0` then `⟪A (u + n), u + n⟫ = ⟪u, A u⟫ + ⟪u, A n⟫`. -/
theorem inner_add_of_orth (A : L2 →L[ℝ] L2) {u n : L2} (h : ⟪A (u + n), n⟫ = 0) :
    ⟪A (u + n), u + n⟫ = ⟪u, A u⟫ + ⟪u, A n⟫ := by
  rw [inner_add_right, h, add_zero, map_add, inner_add_left, real_inner_comm u (A u),
    real_inner_comm u (A n)]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Neutral inputs, the Schur complement and extension by zero -/

/-- The inputs neutral on every charge, `⟪w_i, u⟫ = 0` for all `i`. -/
def neutralSp (w : ι → L2) : Submodule ℝ L2 :=
  (Submodule.span ℝ (Set.range w))ᗮ

instance (w : ι → L2) : (neutralSp w).HasOrthogonalProjection := by
  unfold neutralSp
  infer_instance

omit [Fintype ι] [DecidableEq ι] in
theorem mem_neutralSp {w : ι → L2} {u : L2} : u ∈ neutralSp w ↔ ∀ i, ⟪w i, u⟫ = 0 := by
  unfold neutralSp
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h i
    exact h _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro h v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨i, rfl⟩ := hv
      exact h i
    | zero => exact inner_zero_left _
    | add a c _ _ ha hc => rw [inner_add_left, ha, hc, add_zero]
    | smul r a _ ha => rw [real_inner_smul_left, ha, mul_zero]

/-- The matrix `c⁻¹ (⟪ζ_i, A ζ_j⟫ + ⟪ζ_i, A R ζ_j⟫)`, `A = T - 1`, of the form of `A` along
the lift `a ↦ Σ_j a_j (ζ_j + R ζ_j)`. -/
def schurOf (T R : L2 →L[ℝ] L2) (ζ : ι → L2) (c : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => c⁻¹ * (⟪ζ i, (T - 1) (ζ j)⟫ + ⟪ζ i, (T - 1) (R (ζ j))⟫)

/-- The Schur complement `S_ij = c⁻¹ (⟪ζ_i, A ζ_j⟫ + ⟪ζ_i, A D⁻¹ P A ζ_j⟫)` of the form of
`A = T - 1` against the neutral inputs, `P` the projection onto them and `D = 1 - P T P`. -/
def schurMat (T : L2 →L[ℝ] L2) (w ζ : ι → L2) (c : ℝ) : Matrix ι ι ℝ :=
  schurOf T (Ring.inverse (1 - (neutralSp w).starProjection ∘L T ∘L (neutralSp w).starProjection)
    ∘L (neutralSp w).starProjection ∘L (T - 1)) ζ c

/-- Extension by zero of vectors on `K`. -/
def extZ (K : Finset ι) : (↥K → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun a i := if h : i ∈ K then a ⟨i, h⟩ else 0
  map_add' a a' := by
    funext i
    by_cases h : i ∈ K <;> simp [h]
  map_smul' c a := by
    funext i
    by_cases h : i ∈ K <;> simp [h]

omit [Fintype ι] in
theorem extZ_apply_mem {K : Finset ι} (a : ↥K → ℝ) (i : ↥K) : extZ K a i = a i := by
  simp [extZ]

omit [Fintype ι] in
theorem extZ_apply_notMem {K : Finset ι} (a : ↥K → ℝ) {i : ι} (hi : i ∉ K) :
    extZ K a i = 0 := by
  simp [extZ, hi]

omit [DecidableEq ι] in
theorem sum_eq_sum_subtype {M : Type*} [AddCommMonoid M] (K : Finset ι) (f : ι → M)
    (hf : ∀ i, i ∉ K → f i = 0) : ∑ i, f i = ∑ i : ↥K, f i := by
  rw [Finset.sum_coe_sort K f]
  exact (Finset.sum_subset (Finset.subset_univ K) fun i _ hi => hf i hi).symm

theorem toBilin'_submatrix_extZ (Y : Matrix ι ι ℝ) (K : Finset ι) (a : ↥K → ℝ) :
    Matrix.toBilin' (Y.submatrix (Subtype.val : ↥K → ι) Subtype.val) a a =
      Matrix.toBilin' Y (extZ K a) (extZ K a) := by
  rw [Matrix.toBilin'_apply, Matrix.toBilin'_apply]
  symm
  rw [sum_eq_sum_subtype K _ fun i hi => by simp [extZ_apply_notMem a hi]]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_eq_sum_subtype K _ fun j hj => by simp [extZ_apply_notMem a hj]]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [extZ_apply_mem, extZ_apply_mem, Matrix.submatrix_apply]

/-! ### The penalty -/

omit [DecidableEq ι] in
theorem inner_penalty (g : ℝ) (Q : Matrix ι ι ℝ) (w : ι → L2) (u v : L2) :
    ⟪penalty g Q w u, v⟫ = 2 * g * ∑ i, ∑ j, Q i j * ⟪w j, u⟫ * ⟪w i, v⟫ := by
  simp only [penalty, _root_.smul_apply, _root_.sum_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, real_inner_smul_left, sum_inner, mul_assoc]

omit [DecidableEq ι] in
theorem inner_penalty_of_mem (g : ℝ) (Q : Matrix ι ι ℝ) (w : ι → L2) (u : L2) {v : L2}
    (hv : v ∈ neutralSp w) : ⟪penalty g Q w u, v⟫ = 0 := by
  rw [inner_penalty]
  simp [mem_neutralSp.1 hv]

omit [DecidableEq ι] in
theorem inner_penalty_comm (g : ℝ) {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) (w : ι → L2)
    (u v : L2) : ⟪penalty g Q w u, v⟫ = ⟪penalty g Q w v, u⟫ := by
  rw [inner_penalty, inner_penalty, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hQ.apply i j]
  ring

/-! ### Coordinates -/

theorem inner_linearCombination {w ζ : ι → L2}
    (hwζ : ∀ i j, ⟪w i, ζ j⟫ = if i = j then 1 else 0) (i : ι) (v : ι → ℝ) :
    ⟪w i, Fintype.linearCombination ℝ ζ v⟫ = v i := by
  rw [Fintype.linearCombination_apply, inner_sum]
  simp [real_inner_smul_right, hwζ]

omit [DecidableEq ι] in
theorem inner_linearCombination_map (ζ : ι → L2) (M : L2 →L[ℝ] L2) (v : ι → ℝ) :
    ⟪Fintype.linearCombination ℝ ζ v, M (Fintype.linearCombination ℝ ζ v)⟫ =
      ∑ i, ∑ j, v i * v j * ⟪ζ i, M (ζ j)⟫ := by
  rw [Fintype.linearCombination_apply, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, real_inner_smul_left, real_inner_smul_right]
  ring

/-- The coordinates `(a, n) ↦ Σ_{i ∈ K} a_i ζ_i + n` on the inputs neutral on the charges
outside `K`. -/
def coordMap (w ζ : ι → L2) (K : Finset ι) : (↥K → ℝ) × neutralSp w →ₗ[ℝ] L2 :=
  (Fintype.linearCombination ℝ ζ ∘ₗ extZ K).coprod (neutralSp w).subtype

theorem coordMap_apply (w ζ : ι → L2) (K : Finset ι) (a : ↥K → ℝ) (n : neutralSp w) :
    coordMap w ζ K (a, n) = Fintype.linearCombination ℝ ζ (extZ K a) + n :=
  rfl

theorem inner_coordMap {w ζ : ι → L2} (hwζ : ∀ i j, ⟪w i, ζ j⟫ = if i = j then 1 else 0)
    (K : Finset ι) (i : ι) (a : ↥K → ℝ) (n : neutralSp w) :
    ⟪w i, coordMap w ζ K (a, n)⟫ = extZ K a i := by
  rw [coordMap_apply, inner_add_right, inner_linearCombination hwζ, mem_neutralSp.1 n.2 i,
    add_zero]

theorem coordMap_injective {w ζ : ι → L2} (hwζ : ∀ i j, ⟪w i, ζ j⟫ = if i = j then 1 else 0)
    (K : Finset ι) : Function.Injective (coordMap w ζ K) := by
  refine (injective_iff_map_eq_zero _).2 ?_
  rintro ⟨a, n⟩ h
  have ha : a = 0 := by
    funext i
    have := inner_coordMap hwζ K i a n
    rw [h, inner_zero_right, extZ_apply_mem] at this
    exact this.symm
  subst ha
  rw [coordMap_apply, map_zero, map_zero, zero_add] at h
  have hn : n = 0 := Subtype.ext h
  rw [hn]
  rfl

theorem range_coordMap {w ζ : ι → L2} (hwζ : ∀ i j, ⟪w i, ζ j⟫ = if i = j then 1 else 0)
    (K : Finset ι) : LinearMap.range (coordMap w ζ K) = ⨅ i ∈ Kᶜ, (ℝ ∙ w i)ᗮ := by
  ext u
  simp only [LinearMap.mem_range, Submodule.mem_iInf,
    Submodule.mem_orthogonal_singleton_iff_inner_right, Finset.mem_compl]
  constructor
  · rintro ⟨⟨a, n⟩, rfl⟩ i hi
    rw [inner_coordMap hwζ, extZ_apply_notMem _ hi]
  · intro hu
    have hext : extZ K (fun i => ⟪w i, u⟫) = fun i => ⟪w i, u⟫ := by
      funext i
      by_cases hi : i ∈ K
      · exact extZ_apply_mem _ ⟨i, hi⟩
      · rw [extZ_apply_notMem _ hi, hu i hi]
    have hn : u - Fintype.linearCombination ℝ ζ (extZ K fun i => ⟪w i, u⟫) ∈ neutralSp w := by
      refine mem_neutralSp.2 fun j => ?_
      rw [inner_sub_right, inner_linearCombination hwζ, hext, sub_self]
    refine ⟨(fun i => ⟪w i, u⟫, ⟨_, hn⟩), ?_⟩
    rw [coordMap_apply]
    exact add_sub_cancel _ _

/-! ### The index identity -/

/-- **Inertia along a stationary lift.** Let `T` be symmetric, `⟪w_i, ζ_j⟫ = δ_ij`, and let
`R` map into the neutral inputs `𝒩` with `⟪(T - 1) (u + R u), z⟫ = 0` for `z ∈ 𝒩`, the form
`⟪(T - 1) z, z⟫` being nonpositive on `𝒩`. For a symmetric `Q`, `g > 0` and a set `K` of
indices, the positive dimension of `T - penalty g Q w` on the inputs with `⟪w_i, u⟫ = 0` for
`i ∉ K` is `n₊((S - Q)_K)`, `S = schurOf T R ζ (2g)`: in the coordinates
`(a, n) ↦ Σ_{i ∈ K} a_i ζ_i + n` the lift `a ↦ R (Σ_i a_i ζ_i)` is stationary, and along it the
form is `2g aᵀ (S - Q)_K a`. -/
theorem posDim_sub_penalty_eq_of_lift {T R : L2 →L[ℝ] L2} (hT : ∀ u v, ⟪T u, v⟫ = ⟪u, T v⟫)
    {w ζ : ι → L2} (hwζ : ∀ i j, ⟪w i, ζ j⟫ = if i = j then 1 else 0)
    (hRmem : ∀ u, R u ∈ neutralSp w)
    (hRst : ∀ u, ∀ z ∈ neutralSp w, ⟪(T - 1) (u + R u), z⟫ = 0)
    (hneg : ∀ z ∈ neutralSp w, ⟪(T - 1) z, z⟫ ≤ 0)
    {g : ℝ} (hg : 0 < g) {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) (K : Finset ι) :
    posDim (T - penalty g Q w) (⨅ i ∈ Kᶜ, (ℝ ∙ w i)ᗮ) =
      Trace.posIndex ((schurOf T R ζ (2 * g) - Q).submatrix (Subtype.val : ↥K → ι)
        Subtype.val) := by
  have hb_apply : ∀ u v, opForm (T - penalty g Q w - 1) u v =
      ⟪(T - 1) u, v⟫ - ⟪penalty g Q w u, v⟫ := by
    intro u v
    simp only [opForm_apply, _root_.sub_apply, one_apply_eq_self, inner_sub_left]
    ring
  have hb_symm : (opForm (T - penalty g Q w - 1)).IsSymm := by
    refine LinearMap.BilinForm.isSymm_def.2 fun u v => ?_
    rw [hb_apply, hb_apply, inner_penalty_comm g hQ w u v]
    simp only [_root_.sub_apply, one_apply_eq_self, inner_sub_left]
    rw [hT u v, real_inner_comm (T v) u, real_inner_comm v u]
  rw [posDim_eq_formIndex (T - penalty g Q w) (coordMap w ζ K) (coordMap_injective hwζ K)
    (range_coordMap hwζ K)]
  let Jl : (↥K → ℝ) →ₗ[ℝ] neutralSp w := LinearMap.codRestrict (neutralSp w)
    ((R : L2 →ₗ[ℝ] L2) ∘ₗ (Fintype.linearCombination ℝ ζ ∘ₗ extZ K)) fun _ => hRmem _
  have hJl_apply : ∀ a, (Jl a : L2) = R (Fintype.linearCombination ℝ ζ (extZ K a)) :=
    fun _ => rfl
  have hstat : ∀ a (z : neutralSp w),
      (opForm (T - penalty g Q w - 1)).compl₁₂ (coordMap w ζ K) (coordMap w ζ K)
        (a, Jl a) (0, z) = 0 := by
    intro a z
    rw [LinearMap.compl₁₂_apply, hb_apply, coordMap_apply, coordMap_apply, map_zero, map_zero,
      zero_add, inner_penalty_of_mem _ _ _ _ z.2, sub_zero, hJl_apply]
    exact hRst _ _ z.2
  have hF : ∀ z : neutralSp w, z ≠ 0 →
      (opForm (T - penalty g Q w - 1)).compl₁₂ (coordMap w ζ K) (coordMap w ζ K)
        (0, z) (0, z) ∉ Ioi 0 := by
    intro z _
    rw [LinearMap.compl₁₂_apply, hb_apply, coordMap_apply, map_zero, map_zero, zero_add,
      inner_penalty_of_mem _ _ _ _ z.2, sub_zero, mem_Ioi, not_lt]
    exact hneg _ z.2
  rw [Comparison.formIndex_eq_of_stationary_lift_of_notMem (isSymm_compl₁₂ hb_symm _) Jl hstat
    hF]
  refine formIndex_Ioi_eq_of_mul (c := 2 * g) (by positivity) fun a => ?_
  rw [LinearMap.compl₁₂_apply, liftGraph_apply, LinearMap.compl₁₂_apply, hb_apply,
    coordMap_apply, hJl_apply, toBilin'_submatrix_extZ]
  generalize extZ K a = v
  have hw' : ∀ i, ⟪w i, Fintype.linearCombination ℝ ζ v +
      R (Fintype.linearCombination ℝ ζ v)⟫ = v i := fun i => by
    rw [inner_add_right, inner_linearCombination hwζ, mem_neutralSp.1 (hRmem _) i, add_zero]
  rw [inner_add_of_orth _ (hRst _ _ (hRmem _)), inner_penalty]
  simp only [hw']
  have e2 : ⟪Fintype.linearCombination ℝ ζ v, (T - 1) (R (Fintype.linearCombination ℝ ζ v))⟫ =
      ∑ i, ∑ j, v i * v j * ⟪ζ i, (T - 1) (R (ζ j))⟫ := by
    simpa only [ContinuousLinearMap.comp_apply] using
      inner_linearCombination_map ζ ((T - 1) ∘L R) v
  rw [inner_linearCombination_map, e2, Matrix.toBilin'_apply]
  simp only [schurOf, Matrix.sub_apply, Matrix.of_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  field_simp

/-- **Haynsworth inertia for the form of `T` minus a penalty on the charges.** Let `T` be
symmetric, `⟪w_i, ζ_j⟫ = δ_ij`, `P` the projection onto the neutral inputs and `‖P T P‖ < 1`.
For a symmetric `Q`, `g > 0` and a set `K` of indices, the positive dimension of
`T - penalty g Q w` on the inputs with `⟪w_i, u⟫ = 0` for `i ∉ K` is `n₊((S - Q)_K)`,
`S = schurMat T w ζ (2g)`; the stationary lift is `R = D⁻¹ P (T - 1)`, `D = 1 - P T P`. -/
theorem posDim_sub_penalty_eq {T : L2 →L[ℝ] L2} (hT : ∀ u v, ⟪T u, v⟫ = ⟪u, T v⟫)
    {w ζ : ι → L2} (hwζ : ∀ i j, ⟪w i, ζ j⟫ = if i = j then 1 else 0)
    (hN : ‖(neutralSp w).starProjection ∘L T ∘L (neutralSp w).starProjection‖ < 1)
    {g : ℝ} (hg : 0 < g) {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) (K : Finset ι) :
    posDim (T - penalty g Q w) (⨅ i ∈ Kᶜ, (ℝ ∙ w i)ᗮ) =
      Trace.posIndex ((schurMat T w ζ (2 * g) - Q).submatrix (Subtype.val : ↥K → ι)
        Subtype.val) := by
  have hR : ∀ u, (Ring.inverse (1 - (neutralSp w).starProjection ∘L T ∘L
      (neutralSp w).starProjection) ∘L (neutralSp w).starProjection ∘L (T - 1)) u =
      Ring.inverse (1 - (neutralSp w).starProjection ∘L T ∘L (neutralSp w).starProjection)
        ((neutralSp w).starProjection ((T - 1) u)) := fun _ => rfl
  refine posDim_sub_penalty_eq_of_lift (R := Ring.inverse (1 - (neutralSp w).starProjection ∘L
    T ∘L (neutralSp w).starProjection) ∘L (neutralSp w).starProjection ∘L (T - 1)) hT hwζ
    (fun u => ?_) (fun u z hz => ?_) (fun _ hz => inner_sub_one_nonpos hN hz) hg hQ K
  · rw [hR]
    exact (lift_spec hN u).1
  · rw [hR]
    exact inner_eq_zero_of_starProjection_eq_zero (lift_spec hN u).2 hz

/-- All indices: `posDim (T - penalty g Q w) ⊤ = n₊(S - Q)`. -/
theorem posDim_top_sub_penalty_eq {T : L2 →L[ℝ] L2} (hT : ∀ u v, ⟪T u, v⟫ = ⟪u, T v⟫)
    {w ζ : ι → L2} (hwζ : ∀ i j, ⟪w i, ζ j⟫ = if i = j then 1 else 0)
    (hN : ‖(neutralSp w).starProjection ∘L T ∘L (neutralSp w).starProjection‖ < 1)
    {g : ℝ} (hg : 0 < g) {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) :
    posDim (T - penalty g Q w) ⊤ = Trace.posIndex (schurMat T w ζ (2 * g) - Q) := by
  have h := posDim_sub_penalty_eq hT hwζ hN hg hQ Finset.univ
  have htop : (⨅ i ∈ (Finset.univ : Finset ι)ᶜ, (ℝ ∙ w i)ᗮ) = ⊤ := by simp
  rw [htop] at h
  rw [h]
  exact formIndex_toBilin'_submatrix_equiv (Ioi 0) _ (Equiv.subtypeUnivEquiv Finset.mem_univ)

/-- Inputs neutral on the charges in `J`, `Q` living on `J × J`:
`posDim (T - penalty g Q w) (⨅_{i ∈ J} w_iᗮ) = n₊(S_{Jᶜ})`. -/
theorem posDim_neutral_sub_penalty_eq {T : L2 →L[ℝ] L2} (hT : ∀ u v, ⟪T u, v⟫ = ⟪u, T v⟫)
    {w ζ : ι → L2} (hwζ : ∀ i j, ⟪w i, ζ j⟫ = if i = j then 1 else 0)
    (hN : ‖(neutralSp w).starProjection ∘L T ∘L (neutralSp w).starProjection‖ < 1)
    {g : ℝ} (hg : 0 < g) {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) (J : Finset ι)
    (hQJ : ∀ i j, Q i j ≠ 0 → i ∈ J ∧ j ∈ J) :
    posDim (T - penalty g Q w) (⨅ i ∈ J, (ℝ ∙ w i)ᗮ) =
      Trace.posIndex ((schurMat T w ζ (2 * g)).submatrix (Subtype.val : ↥Jᶜ → ι)
        Subtype.val) := by
  have h := posDim_sub_penalty_eq hT hwζ hN hg hQ Jᶜ
  rw [compl_compl] at h
  have hsub : (schurMat T w ζ (2 * g) - Q).submatrix (Subtype.val : ↥Jᶜ → ι)
        (Subtype.val : ↥Jᶜ → ι) =
      (schurMat T w ζ (2 * g)).submatrix (Subtype.val : ↥Jᶜ → ι) (Subtype.val : ↥Jᶜ → ι) := by
    ext i j
    have hij : Q i j = 0 := by
      by_contra hne
      exact Finset.mem_compl.1 i.2 (hQJ _ _ hne).1
    simp [hij]
  rw [h, hsub]

end Haynsworth

end LTSmallExp.Local
