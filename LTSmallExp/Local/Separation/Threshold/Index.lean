import LTSmallExp.Local.Separation.Threshold.Defs
import LTSmallExp.Local.Matrix.StripIndex
import LTFixedRank.Matrix.Interlacing

/-!
# Indices of principal submatrices (paper, lines 950–955)

For a symmetric matrix `X` and finite sets of indices:
* `subIdx_mono`: `n₊(X_I) ≤ n₊(X_{I'})` for `I ⊆ I'` (interlacing);
* `subIdx_le_add_card`: `n₊(X_{I'}) ≤ n₊(X_I) + |I' ∖ I|` (one per deletion);
* `subIdx_univ`, `subIdx_submatrix_val`: reindexing, so that a principal submatrix of the
  point matrix is the point matrix of the subcollection (`markMat_comp`);
* `dkr_telescope`: deleting the sites of `S` one at a time.
-/

open MeasureTheory Set

noncomputable section

namespace LTSmallExp.Local

section Index

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem posIdx_eq_card {X : Matrix ι ι ℝ} (hX : X.IsHermitian) :
    posIdx X = ((Finset.univ.filter fun i => 0 < hX.eigenvalues i).card : ℝ) := by
  rw [posIdx, Trace.posIndex_eq_card hX, ENat.toNat_natCast]

omit [Fintype ι] [DecidableEq ι] in
theorem posIdx_submatrix_le_of_range {κ κ' : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ']
    [DecidableEq κ'] {X : Matrix ι ι ℝ} (hX : X.IsHermitian) {f : κ → ι} {f' : κ' → ι}
    (hf : Function.Injective f) (h : range f ⊆ range f') :
    posIdx (X.submatrix f f) ≤ posIdx (X.submatrix f' f') := by
  choose u hu using fun a => h ⟨a, rfl⟩
  have hinj : Function.Injective u := fun a b hab => hf (by rw [← hu a, ← hu b, hab])
  have e : X.submatrix f f = (X.submatrix f' f').submatrix u u := by
    ext a b
    simp [hu]
  rw [e]
  exact posIdx_submatrix_le (hX.submatrix f') hinj

omit [Fintype ι] [DecidableEq ι] in
theorem posIdx_submatrix_congr {κ κ' : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ']
    [DecidableEq κ'] {X : Matrix ι ι ℝ} (hX : X.IsHermitian) {f : κ → ι} {f' : κ' → ι}
    (hf : Function.Injective f) (hf' : Function.Injective f') (h : range f = range f') :
    posIdx (X.submatrix f f) = posIdx (X.submatrix f' f') :=
  le_antisymm (posIdx_submatrix_le_of_range hX hf h.le)
    (posIdx_submatrix_le_of_range hX hf' h.ge)

omit [Fintype ι] in
theorem subIdx_mono {X : Matrix ι ι ℝ} (hX : X.IsHermitian) {I I' : Finset ι} (h : I ⊆ I') :
    subIdx X I ≤ subIdx X I' :=
  posIdx_submatrix_le_of_range hX Subtype.val_injective fun i ⟨a, ha⟩ =>
    ⟨⟨i, ha ▸ h a.2⟩, rfl⟩

omit [Fintype ι] in
theorem subIdx_le_add_card {X : Matrix ι ι ℝ} (hX : X.IsHermitian) {I I' : Finset ι}
    (h : I ⊆ I') : subIdx X I' ≤ subIdx X I + (I' \ I).card := by
  set f : I → I' := fun i => ⟨i.1, h i.2⟩
  have hf : Function.Injective f := fun a b hab => Subtype.ext (congrArg Subtype.val hab :)
  have e : X.submatrix (Subtype.val : I → ι) Subtype.val =
      (X.submatrix (Subtype.val : I' → ι) Subtype.val).submatrix f f := rfl
  have h1 := posIdx_le_submatrix_add (hX.submatrix (Subtype.val : I' → ι)) hf
  rw [← e, Fintype.card_coe, Fintype.card_coe, ← Finset.card_sdiff_of_subset h] at h1
  exact h1

theorem subIdx_univ {X : Matrix ι ι ℝ} (hX : X.IsHermitian) : subIdx X Finset.univ = posIdx X := by
  have e : X = X.submatrix id id := rfl
  conv_rhs => rw [e]
  exact posIdx_submatrix_congr hX Subtype.val_injective Function.injective_id
    (by ext i; simp)

omit [Fintype ι] in
/-- A principal submatrix of a principal submatrix, as a principal submatrix. -/
theorem subIdx_submatrix_val {X : Matrix ι ι ℝ} (hX : X.IsHermitian) (K : Finset ι)
    (B' : Finset K) (B : Finset ι) (hB : ∀ i, i ∈ B ↔ ∃ h : i ∈ K, (⟨i, h⟩ : K) ∈ B') :
    subIdx (X.submatrix (Subtype.val : K → ι) Subtype.val) B' = subIdx X B := by
  unfold subIdx
  rw [Matrix.submatrix_submatrix]
  refine posIdx_submatrix_congr hX (Subtype.val_injective.comp Subtype.val_injective)
    Subtype.val_injective ?_
  ext i
  constructor
  · rintro ⟨⟨⟨j, hjK⟩, hjB⟩, rfl⟩
    exact ⟨⟨j, (hB j).2 ⟨hjK, hjB⟩⟩, rfl⟩
  · rintro ⟨⟨j, hjB⟩, rfl⟩
    obtain ⟨hjK, hjB'⟩ := (hB j).1 hjB
    exact ⟨⟨⟨j, hjK⟩, hjB'⟩, rfl⟩

omit [Fintype ι] in
theorem markMat_comp {κ : Type*} [DecidableEq κ] (s : ι → ℝ) (x : ι → Plane) {f : κ → ι}
    (hf : Function.Injective f) (k : ℝ) :
    markMat (fun a => s (f a)) (fun a => x (f a)) k = (markMat s x k).submatrix f f := by
  ext a b
  simp [markMat, Trace.markMatrix, Trace.yukawaMatrix, hf.eq_iff]

end Index

/-! ### Deleting sites one at a time -/

section Telescope

variable {ι : Type*} [DecidableEq ι]

/-- If deleting a site `i ∈ S` from any collection `K ∋ i` costs `k₀^ρ + ∫_{k₀}^1 (F_K - F_{K∖i})
d(k^ρ) ≤ e_i`, then deleting all of `S ⊆ K` costs at most `Σ_{i ∈ S} e_i`. -/
theorem dkr_telescope {ρ k₀ : ℝ} (F : Finset ι → ℝ → ℝ)
    (hF : ∀ K, IntegrableOn (fun k => F K k * (ρ * k ^ (ρ - 1))) (Ioc k₀ 1)) (e : ι → ℝ)
    (S : Finset ι)
    (h : ∀ K, ∀ i ∈ S, i ∈ K → k₀ ^ ρ + dkr ρ (fun k => F K k - F (K.erase i) k) k₀ 1 ≤ e i) :
    ∀ K, S ⊆ K → (S.card : ℝ) * k₀ ^ ρ + dkr ρ (fun k => F K k - F (K \ S) k) k₀ 1 ≤
      ∑ i ∈ S, e i := by
  induction S using Finset.induction_on with
  | empty =>
    intro K _
    simp [dkr]
  | insert i S hiS ih =>
    intro K hK
    have hiK : i ∈ K := hK (Finset.mem_insert_self i S)
    have hSK : S ⊆ K.erase i := fun j hj =>
      Finset.mem_erase.2 ⟨fun hji => hiS (hji ▸ hj), hK (Finset.mem_insert_of_mem hj)⟩
    have h1 := h K i (Finset.mem_insert_self i S) hiK
    have h2 := ih (fun K' j hj hjK => h K' j (Finset.mem_insert_of_mem hj) hjK) (K.erase i) hSK
    have hset : K.erase i \ S = K \ insert i S := by
      ext j
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, not_or]
      tauto
    rw [hset] at h2
    have hsplit : dkr ρ (fun k => F K k - F (K \ insert i S) k) k₀ 1 =
        dkr ρ (fun k => F K k - F (K.erase i) k) k₀ 1 +
          dkr ρ (fun k => F (K.erase i) k - F (K \ insert i S) k) k₀ 1 := by
      rw [← dkr_add (((hF K).sub (hF (K.erase i))).congr_fun
          (fun k _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioc)
        (((hF (K.erase i)).sub (hF (K \ insert i S))).congr_fun
          (fun k _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioc)]
      exact dkr_congr fun k _ => by ring
    rw [hsplit, Finset.card_insert_of_notMem hiS, Finset.sum_insert hiS]
    push_cast
    linarith

end Telescope

end LTSmallExp.Local
