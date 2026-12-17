import LTSmallExp.Local.Separation.Basic
import LTFixedRank.Matrix.Interlacing

/-!
# Index counts of principal submatrices and integrals against `d(k^ρ)`

Tools for the proof of (iteration) (paper, lines 743–790; blueprint `local-iteration.md` §5).

* `subIdx_le_subIdx_erase_add_one`: deleting one site lowers `n₊` of a principal submatrix by at
  most one (Cauchy interlacing);
* `posIdx_eq_subIdx_univ`: `n₊(X) = n₊(X_ι)`;
* `subIdx_markMat_mono`: raising the marks raises `n₊(M_I(k))`;
* `integrableOn_dkr_subIdx_markMat`, `dkr_one`, `dkr_le_one_sub`: integrals of index counts against
  `d(k^ρ)` on `(a, 1]`, `a > 0`;
* `dkr_telescope_rows`: removing the sites of `S` one at a time, each removal bounded separately.
-/

open MeasureTheory Matrix

noncomputable section

namespace LTSmallExp.Local

section Counts

variable {ι : Type*} [DecidableEq ι]

/-- Deleting one site lowers the index of a principal submatrix by at most one. -/
theorem subIdx_le_subIdx_erase_add_one {X : Matrix ι ι ℝ} (hX : X.IsHermitian) (K : Finset ι)
    (i : ι) : subIdx X K ≤ subIdx X (K.erase i) + 1 := by
  set A := X.submatrix (Subtype.val : K → ι) Subtype.val with hAdef
  have hA : A.IsHermitian := hX.submatrix _
  let f : (K.erase i) → K := fun j => ⟨j.1, Finset.mem_of_mem_erase j.2⟩
  have hf : Function.Injective f := fun a b h => Subtype.ext (congrArg Subtype.val h :)
  have hS : (A.submatrix f f).IsHermitian := hA.submatrix f
  have h := LTFixedRank.card_eigenvalues_le_submatrix_add (R := Set.Ioi 0) hA hf hS 0
  have hcard : Fintype.card K - Fintype.card (K.erase i) ≤ 1 := by
    rw [Fintype.card_coe, Fintype.card_coe]
    have := Finset.pred_card_le_card_erase (s := K) (a := i)
    omega
  simp only [sub_zero, Set.mem_Ioi] at h
  have e : X.submatrix (Subtype.val : K.erase i → ι) Subtype.val = A.submatrix f f := rfl
  unfold subIdx posIdx
  rw [e, Trace.posIndex_eq_card hA, Trace.posIndex_eq_card hS, ENat.toNat_natCast,
    ENat.toNat_natCast]
  exact_mod_cast h.trans (by omega)

/-- `n₊(X)` is the index of the principal submatrix on all sites. -/
theorem posIdx_eq_subIdx_univ [Fintype ι] {X : Matrix ι ι ℝ} (hX : X.IsHermitian) :
    posIdx X = subIdx X Finset.univ := by
  set f : ↥(Finset.univ : Finset ι) → ι := Subtype.val
  have hf : Function.Injective f := Subtype.val_injective
  have hS : (X.submatrix f f).IsHermitian := hX.submatrix f
  have h1 := LTFixedRank.card_eigenvalues_submatrix_le (R := Set.Ioi 0) hX hf hS 0
  have h2 := LTFixedRank.card_eigenvalues_le_submatrix_add (R := Set.Ioi 0) hX hf hS 0
  have hc : Fintype.card ι - Fintype.card (Finset.univ : Finset ι) = 0 := by
    rw [Fintype.card_coe, Finset.card_univ, Nat.sub_self]
  rw [hc, add_zero] at h2
  simp only [sub_zero, Set.mem_Ioi] at h1 h2
  unfold subIdx posIdx
  rw [Trace.posIndex_eq_card hX, Trace.posIndex_eq_card hS, ENat.toNat_natCast,
    ENat.toNat_natCast]
  exact_mod_cast le_antisymm h2 h1

/-- Raising the marks raises the index of `M_K(k)`. -/
theorem subIdx_markMat_mono {s s' : ι → ℝ} (hss' : ∀ i, s i ≤ s' i) (x : ι → Plane) (k : ℝ)
    (K : Finset ι) : subIdx (markMat s x k) K ≤ subIdx (markMat s' x k) K := by
  unfold subIdx posIdx
  set A := (markMat s x k).submatrix (Subtype.val : K → ι) Subtype.val
  set B := (markMat s' x k).submatrix (Subtype.val : K → ι) Subtype.val
  have hBA : B = A + Matrix.diagonal fun i : K => s' i - s i := by
    ext i j
    simp only [A, B, Matrix.add_apply, Matrix.submatrix_apply, markMat, Trace.markMatrix,
      Trace.yukawaMatrix, Matrix.of_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · have : (i : ι) ≠ j := fun h => hij (Subtype.ext h)
      simp [hij, this]
  have hle : Trace.posIndex A ≤ Trace.posIndex B := by
    refine Trace.posIndex_mono fun v => ?_
    rw [hBA, Matrix.add_mulVec, dotProduct_add]
    have : 0 ≤ v ⬝ᵥ (Matrix.diagonal (fun i : K => s' i - s i) *ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_nonneg fun i _ => ?_
      rw [show v i * ((s' i - s i) * v i) = (s' i - s i) * (v i * v i) by ring]
      exact mul_nonneg (sub_nonneg.2 (hss' i)) (mul_self_nonneg _)
    linarith
  have hfin : Trace.posIndex B ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) LTFixedRank.formIndex_le_finrank
  exact_mod_cast ENat.toNat_le_toNat hle hfin

/-- `k ↦ n₊(M_K(k))` is integrable against `d(k^ρ)` on `(a, b]`, `a > 0`. -/
theorem integrableOn_dkr_subIdx_markMat (s : ι → ℝ) (x : ι → Plane) (K : Finset ι) {ρ a : ℝ}
    (ha : 0 < a) (b : ℝ) :
    IntegrableOn (fun k => subIdx (markMat s x k) K * (ρ * k ^ (ρ - 1))) (Set.Ioc a b) := by
  have hm : Measurable fun k => subIdx (markMat s x k) K := by
    simpa using measurable_subIdx_markMat s x (P := 0) Matrix.isSymm_zero K
  refine integrableOn_dkr (M := K.card) ha hm fun k => ?_
  rw [abs_of_nonneg (subIdx_nonneg _ _)]
  exact subIdx_le_card (markMat_isHermitian s x k) K

end Counts

/-! ### Integrals against `d(k^ρ)` -/

/-- `∫_{(a, 1]} d(k^ρ) = 1 - a^ρ`. -/
theorem dkr_one {ρ a : ℝ} (hρ : 0 < ρ) (ha1 : a ≤ 1) :
    dkr ρ (fun _ => 1) a 1 = 1 - a ^ ρ := by
  have hρ0 := hρ.ne'
  show ∫ k in Set.Ioc a 1, 1 * (ρ * k ^ (ρ - 1)) = _
  rw [← intervalIntegral.integral_of_le ha1, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)), sub_add_cancel,
    Real.one_rpow]
  field_simp

theorem dkr_le_one_sub {ρ a : ℝ} {f : ℝ → ℝ} (hρ : 0 < ρ) (ha : 0 < a) (ha1 : a ≤ 1)
    (hf : IntegrableOn (fun k => f k * (ρ * k ^ (ρ - 1))) (Set.Ioc a 1))
    (hle : ∀ k ∈ Set.Ioc a 1, f k ≤ 1) : dkr ρ f a 1 ≤ 1 - a ^ ρ := by
  rw [← dkr_one hρ ha1]
  refine setIntegral_mono_on hf ?_ measurableSet_Ioc fun k hk => ?_
  · exact integrableOn_dkr (M := 1) ha measurable_const fun _ => by simp
  · exact mul_le_mul_of_nonneg_right (hle k hk)
      (mul_nonneg hρ.le (Real.rpow_nonneg (ha.trans hk.1).le _))

/-- Removing the sites of `S ⊆ K` one at a time: if each removal of a site `i ∈ S` from any `K ∋ i`
costs `κ + ∫ (N_K - N_{K ∖ i}) d(k^ρ) ≤ e_i`, then
`|S| κ + ∫ (N_K - N_{K ∖ S}) d(k^ρ) ≤ Σ_{i ∈ S} e_i`. -/
theorem dkr_telescope_rows {ι : Type*} [DecidableEq ι] {N : Finset ι → ℝ → ℝ} {ρ a b κ : ℝ}
    (hN : ∀ K, IntegrableOn (fun k => N K k * (ρ * k ^ (ρ - 1))) (Set.Ioc a b)) (e : ι → ℝ) :
    ∀ S : Finset ι, (∀ i ∈ S, ∀ K : Finset ι, i ∈ K →
        κ + dkr ρ (fun k => N K k - N (K.erase i) k) a b ≤ e i) →
      ∀ K : Finset ι, S ⊆ K →
        (S.card : ℝ) * κ + dkr ρ (fun k => N K k - N (K \ S) k) a b ≤ ∑ i ∈ S, e i := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _ K _
    simp [dkr]
  | insert j S hj ih =>
    intro he K hK
    have hjK : j ∈ K := hK (Finset.mem_insert_self j S)
    have hSK : S ⊆ K := (Finset.subset_insert j S).trans hK
    have h1 := ih (fun i hi => he i (Finset.mem_insert_of_mem hi)) K hSK
    have h2 := he j (Finset.mem_insert_self j S) (K \ S) (Finset.mem_sdiff.2 ⟨hjK, hj⟩)
    have hint : ∀ K₁ K₂ : Finset ι,
        IntegrableOn (fun k => (N K₁ k - N K₂ k) * (ρ * k ^ (ρ - 1))) (Set.Ioc a b) :=
      fun K₁ K₂ => ((hN K₁).sub (hN K₂)).congr_fun (fun k _ => by simp only [Pi.sub_apply]; ring)
        measurableSet_Ioc
    have hsplit : dkr ρ (fun k => N K k - N (K \ insert j S) k) a b =
        dkr ρ (fun k => N K k - N (K \ S) k) a b +
          dkr ρ (fun k => N (K \ S) k - N ((K \ S).erase j) k) a b := by
      rw [← dkr_add (hint _ _) (hint _ _)]
      refine dkr_congr fun k _ => ?_
      simp only [Finset.sdiff_insert]
      ring
    rw [hsplit, Finset.card_insert_of_notMem hj, Finset.sum_insert hj]
    push_cast
    linarith

end LTSmallExp.Local
