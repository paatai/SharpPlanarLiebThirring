import LTSmallExp.Comparison.TraceExp.ElimDefs
import LTSmallExp.Comparison.Inertia

/-!
# Section 10, the counts at real momentum: the forms on the diagonal and the excess columns

(paper, lines 1570–1572 and 1618–1621.) The values of `realForm` and `embForm` on the diagonal,
and the excess columns: on the vectors whose excess scalars vanish, the form (realform) with all
mixed columns equals the one with the excess columns removed, so (I2) costs one per column.
-/

open MeasureTheory Matrix Set
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L2 L2C H1 toL2 innerU formV formIndex)

namespace RealFormData

variable {N : ℕ} (D : RealFormData N)

/-- `realForm` on the diagonal. -/
theorem realForm_self (S : Finset (Fin N)) (x : ℝ) (v : (Fin N → ℝ) × L2) :
    D.realForm S x v v =
      Matrix.toBilin' ((D.M₀ x).map Complex.re) v.1 v.1 +
        2 * Real.pi * (2 * ⟪bddMulL2 (fun y => Real.sqrt (D.R y)) v.2,
            ∑ i ∈ S, v.1 i • reL2 (D.field i x)⟫_ℝ +
          D.α ^ 2 * ⟪bddMulL2 (fun y => Real.sqrt (D.R y)) v.2,
            LTFixedRank.resolvent 0 (Real.exp x) (bddMulL2 (fun y => Real.sqrt (D.R y)) v.2)⟫_ℝ -
          ⟪bddMulL2 (fun y => 1 - D.θ y) v.2, v.2⟫_ℝ +
          ⟪bddMulL2 D.Z (LTFixedRank.resolvent 0 (Real.exp x)
              (bddMulL2 (fun y => Real.sqrt (D.R y)) v.2)),
            LTFixedRank.resolvent 0 (Real.exp x) (bddMulL2 (fun y => Real.sqrt (D.R y)) v.2)⟫_ℝ) := by
  simp [realForm, LinearMap.sum_apply, smul_eq_mul, inner_sum, real_inner_smul_right]
  ring

end RealFormData

/-- The excess columns (lines 1618–1621). -/
theorem elim_excess_aux {N : ℕ} (D : RealFormData N) (P : ElimChoice) (x : ℝ) :
    formIndex (Ici 0) (D.realForm Finset.univ x) ≤
      (D.exc P).card + formIndex (Ici 0) (D.realForm (Finset.univ \ D.exc P) x) := by
  set S := D.exc P
  let L : (Fin N → ℝ) × L2 →ₗ[ℝ] (S → ℝ) :=
    LinearMap.pi fun i : S => (LinearMap.proj (i : Fin N)) ∘ₗ LinearMap.fst ℝ (Fin N → ℝ) L2
  have h := LTSmallExp.Comparison.formIndex_le_add_finrank_of_eqOn_ker (R := Ici 0)
    (B := D.realForm Finset.univ x) (B' := D.realForm (Finset.univ \ S) x) L ?_
  · rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, add_comm] at h
    exact h
  · intro v hv
    have hv' : ∀ i ∈ S, v.1 i = 0 := fun i hi => by
      have := congr_fun (LinearMap.mem_ker.1 hv) ⟨i, hi⟩
      simpa [L] using this
    have hU : ∑ i, v.1 i • reL2 (D.field i x) =
        ∑ i ∈ Finset.univ \ S, v.1 i • reL2 (D.field i x) := by
      rw [← Finset.sum_sdiff (Finset.subset_univ S)]
      rw [Finset.sum_eq_zero (s := S) (fun i hi => by rw [hv' i hi, zero_smul]), add_zero]
    rw [D.realForm_self, D.realForm_self, hU]

end LTSmallExp.Comparison
