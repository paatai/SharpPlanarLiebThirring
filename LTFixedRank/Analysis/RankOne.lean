import LTFixedRank.Analysis.FormBound

/-!
# Rank-one bounds on the constants `L_N`

* `kSq_succ_le`, `kSq_le_kSq_one`: the min–max values are nonincreasing, `k_{j+1}² ≤ k_j²`.
* `L_one_ne_top`: the rank-one Lieb–Thirring inequality `L_1 < ∞` for `γ > 0`.
* `L_pred_le`, `L_le_mul`: `L_{j-1} ≤ L_j ≤ j · L_1`.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace LTFixedRank

theorem kSq_succ_le (V : Plane → ℝ) (j : ℕ) : kSq V (j + 1) ≤ kSq V j := by
  refine iSup₂_le fun F hF => iSup_le fun hrank => ?_
  obtain ⟨b, hb⟩ := exists_linearIndependent_of_le_finrank (R := ℝ) (M := F)
    (n := j) (by omega)
  set G : Submodule ℝ (Plane → ℝ) := Submodule.span ℝ (Set.range (F.subtype ∘ b))
  have hGF : G ≤ F := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (b i).2
  have hGrank : Module.finrank ℝ G = j := by
    rw [finrank_span_eq_card (hb.map' F.subtype (Submodule.ker_subtype F)), Fintype.card_fin]
  refine le_iSup_of_le G (le_iSup_of_le (hGF.trans hF) (le_iSup_of_le hGrank ?_))
  exact iInf_mono fun f => iInf_mono' fun hf => ⟨hGF hf, le_rfl⟩

theorem kSq_le_kSq_one (V : Plane → ℝ) (j : ℕ) : kSq V (j + 1) ≤ kSq V 1 := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact (kSq_succ_le V (j + 1)).trans ih

/-- **Rank-one Lieb–Thirring**: `L_1 < ∞` for `γ > 0`. -/
theorem L_one_ne_top {γ : ℝ} (hγ : 0 < γ) : L 1 γ ≠ ⊤ := L_ne_top hγ 1

/-- `L_{j-1} ≤ L_j`. -/
theorem L_pred_le (j : ℕ) (γ : ℝ) : L (j - 1) γ ≤ L j γ :=
  iSup₂_mono fun _ _ => ENNReal.div_le_div_right
    (Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (Nat.sub_le j 1))) _

/-- `L_j ≤ j · L_1`. -/
theorem L_le_mul (j : ℕ) {γ : ℝ} (hγ : 0 < γ) : L j γ ≤ j * L 1 γ := by
  refine iSup₂_le fun V hV => ?_
  have h1 : kSq V 1 ^ γ / potentialNorm γ V ≤ L 1 γ :=
    le_iSup₂_of_le V hV (by simp [momentSum])
  calc momentSum j γ V / potentialNorm γ V
      ≤ (j * kSq V 1 ^ γ) / potentialNorm γ V := by
        refine ENNReal.div_le_div_right ?_ _
        calc momentSum j γ V ≤ ∑ _i ∈ Finset.range j, kSq V 1 ^ γ :=
              Finset.sum_le_sum fun i _ => ENNReal.rpow_le_rpow (kSq_le_kSq_one V i) hγ.le
          _ = j * kSq V 1 ^ γ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = j * (kSq V 1 ^ γ / potentialNorm γ V) := mul_div_assoc _ _ _
    _ ≤ j * L 1 γ := by gcongr

end LTFixedRank
